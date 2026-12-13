#!/usr/bin/env python3
"""Independent finite tests for Rates 1.1. Python >= 3.10, no dependencies.
Technical work by ChatGPT/Codex under Willy Nilsson's direction.
The matrix code tests equality directly. No result depends on these examples.
"""
from functools import lru_cache
from collections import Counter
from itertools import product
from random import Random

def check(ok, *msg):
    if not ok:
        raise AssertionError(msg)

# Unitriangular matrices, represented by places above the diagonal.
# Two commuting blocks have respective classes k and c. The first is marked.
def matrix_trial(k, c, p, seed, trials):
    rng = Random(seed)
    n = k + c + 2
    ij = tuple((i,j) for i in range(n) for j in range(i+1,n)
               if (i <= k) == (j <= k))
    loc = dict(zip(ij,range(len(ij))))
    routes = [[(loc[i,t],loc[t,j]) for t in range(i+1,j)] for i,j in ij]
    one = (0,)*len(ij)
    def red(a): return a % p if p else a
    @lru_cache(maxsize=4000)
    def mul(a,b):
        if a==one: return b
        if b==one: return a
        return tuple(red(a[l]+b[l]+sum(a[i]*b[j] for i,j in r)) for l,r in enumerate(routes))
    @lru_cache(maxsize=2000)
    def inv(a):
        if a==one: return a
        b=list(one)
        for l in sorted(range(len(ij)),key=lambda l:ij[l][1]-ij[l][0]):
            b[l]=red(-a[l]-sum(a[i]*b[j] for i,j in routes[l]))
        b=tuple(b)
        check(mul(a,b)==mul(b,a)==one)
        return b
    def conj(a,b): return mul(mul(a,b),inv(a))
    def br(a,b): return mul(conj(a,b),inv(b))
    def value(xs):
        a=one
        for z in xs: a=mul(a,z[0])
        return a
    def letter(i):
        # Indices 0,...,k-1 are the first block. The others name the second.
        j=i+int(i>=k)
        m=list(one);m[loc[j,j+1]]=red(rng.choice((-1,1,1)))
        return (tuple(m),1,1<<i,(0,i))
    def rev(a):
        t=a[3]
        return (inv(a[0]),a[1],a[2],t if a[1]==1 else (1,t[2],t[1]))
    def bracket(a,b):
        v=br(a[0],b[0]);w=a[1]+b[1]
        check(all(not x or j-i>=w for (i,j),x in zip(ij,v)))
        return (v,w,a[2]|b[2],(1,a[3],b[3]))
    def top(z):
        return z[2] & ((1<<k)-1) == (1<<k)-1
    def key(a): return (a[1],a[3])
    stats=Counter()
    def conjugate_word(pre,body):
        out=list(body)
        for a in reversed(pre):
            tmp=[]
            for x in out:
                if x[1]<c and a[1]+x[1]<=c:
                    y=bracket(a,x)
                    if y[0]!=one:
                        tmp.append(y)
                        stats['outer corrections']+=1
                tmp.append(x)
            out=tmp
        check(value(out)==conj(value(pre),value(body)))
        return out
    def combine(A,B):
        a,g,i,left=A;b,h,j,right=B
        res=[]
        for u in reversed(range(len(a))):
            for v,y in enumerate(b):
                x=a[u]
                if x[1]+y[1]>c: continue
                z=bracket(x,y)
                if z[0]==one and z[1]>i+j: continue
                res+=conjugate_word(a[:u]+b[:v],[z])
        check(value(res)==br(g,h))
        check(len(res)<=len(a)*len(b)*(1+len(a)+len(b))**(c-i-j))
        exact=[bracket(x,y) for x in reversed(left) for y in right]
        check([z for z in res if z[1]==i+j]==exact)
        check(all(z[1]>=i+j for z in res))
        return res,br(g,h),i+j,exact
    # This independently implements the extraction in WeightedCollection.lean.
    # Mass bounds do not enter any group equality.
    def sort(xs):
        frozen=[];remaining=xs
        while remaining:
            lo=min(map(key,remaining))
            front=[];back=[]
            for x in reversed(remaining):
                if key(x)==lo:
                    front.insert(0,x)
                    continue
                moving=[x]
                for y in front:
                    bigger=[]
                    for v in moving:
                        z=bracket(rev(y),v)
                        check(mul(v[0],y[0])==mul(y[0],mul(z[0],v[0])))
                        if z[0]!=one:
                            check(key(z)>key(v) and not top(z) and z[1]>k)
                            bigger.append(z)
                            stats['nontrivial sort corrections']+=1
                        bigger.append(v)
                    moving=bigger
                back=moving+back
            check(value(remaining)==mul(value(front),value(back)))
            frozen+=front
            remaining=back
        check(value(frozen)==value(xs) and list(map(key,frozen))==sorted(map(key,frozen)))
        return frozen
    for _ in range(trials):
        total=one;core=one;rest=[]
        for stage in range(1+rng.randrange(4)):
            neg=rng.randrange(2)
            branches=[]
            for i in range(k):
                pre=[letter(rng.randrange(k+c)) for _ in range(rng.randrange(4))]
                body=[letter(i),letter(k+i)]
                if k==1 or rng.randrange(3)==0: body+=[letter(k+rng.randrange(c))]
                if i==0: body*=rng.randrange(4)
                choice=conjugate_word(pre,body)
                naive=value(body)
                direct=conj(value(pre),naive)
                stats['outer conjugations changing value']+=int(direct!=naive)
                check([a for a in choice if a[1]==1]==body)
                branches.append((choice,direct,1,body))
            while len(branches)>1:
                pos=rng.randrange(len(branches)-1)
                branches[pos:pos+2]=[combine(*branches[pos:pos+2])]
            A,direct,h,leads=branches[0]
            check(h==k and value(A)==direct)
            retained=[x for x in leads if top(x)]
            r=[x for x in A if x[0]!=one and not top(x)]
            check(all(x[0]==one or x[1]==k for x in A if top(x)))
            check(mul(value(retained),value(r))==direct)
            if neg:
                direct=inv(direct)
                r=[rev(x) for x in reversed(r)]
                retained=[rev(x) for x in reversed(retained)]
            stats['negative products']+=neg
            total=mul(total,direct)
            core=mul(core,value(retained))
            rest+=r
            stats['trees']+=1
            stats['leading slots']+=len(leads)
        final=sort(rest)
        check(total==mul(core,value(final))==mul(value(final),core))
        check(all(k<=a[1]<=c and not top(a) and a[0]!=one for a in final))
        stats['lists']+=1
        stats['nontrivial retained']+=int(core!=one)
        stats['nontrivial residual']+=int(value(final)!=one)
    return stats

def all_matrices():
    s=Counter()
    for p in (0,2,3,4,5):
        for k,c in ((1,4),(2,4),(2,5),(3,4),(3,5)):
            s.update(matrix_trial(k,c,p,1931+317*k+19*p+c,40))
    check(s['lists']==1000 and s['nontrivial sort corrections']>0)
    print("Unitriangular matrices over integers and mod 2, 3, 4, 5")
    for a,b in sorted(s.items()): print(a,b)

def witt():
    # F4 = F2[t]/(t^2+t+1). The integer 2 represents t, 3 represents t^2.
    # independently use A=(Z/4)[t]/(t^2+t+1), with elements (a,b) = a+bt.
    def f(u,v):
        a,b=u%2,u//2; c,d=v%2,v//2
        return (a*c+b*d)%2+2*((b*c+a*d+b*d)%2)
    def sq(x): return f(x,x)
    def plus(u,v): return ((u[0]+v[0])%4,(u[1]+v[1])%4)
    def times(u,v):
        a,b=u;c,d=v
        return ((a*c-b*d)%4,(a*d+b*c-b*d)%4)
    teich=((0,0),(1,0),(0,1),(3,3))
    W=list(product(range(4),repeat=2))
    lift={(a,b):plus(teich[a],times((2,0),teich[sq(b)])) for a,b in W}
    check(len(set(lift.values()))==16)
    def wplus(x,y):return (x[0]^y[0],x[1]^y[1]^f(x[0],y[0]))
    def wtimes(x,y):return (f(x[0],y[0]),f(sq(x[0]),y[1])^f(x[1],sq(y[0])))
    for x,y in product(W,repeat=2):
        check(lift[wplus(x,y)]==plus(lift[x],lift[y]))
        check(lift[wtimes(x,y)]==times(lift[x],lift[y]))
    def image(a,b,c,d):
        u,v,w,t=a[0],b[0],c[0],d[0]
        return ((u,v,0,0,0,0,0),(w,t,0,0,0,0,0),
                (0,0,sq(u),sq(v),0,0,0),(0,0,sq(w),sq(t),0,0,0),
                (0,0,f(u,w),f(v,t),f(u,t)^f(v,w),0,0),
                (0,0,a[1],b[1],f(u,v),sq(u),sq(v)),
                (0,0,c[1],d[1],f(w,t),sq(w),sq(t)))
    def product_matrix(m,n):
        a,b,c,d=m;e,g,h,j=n
        def dot(x,y,u,v): return wplus(wtimes(x,u),wtimes(y,v))
        return (dot(a,b,e,h),dot(a,b,g,j),dot(c,d,e,h),dot(c,d,g,j))
    mult=[[f(i,j) for j in range(4)] for i in range(4)]
    def dot(u,v):
        a=0
        for b,c in zip(u,v): a ^= mult[b][c]
        return a
    def times7(A,B):
        cols=list(zip(*B))
        return tuple(tuple(dot(row,col) for col in cols) for row in A)
    def invert(x):
        return next(y for y in W if wtimes(x,y)==(1,0))
    def inv(m):
        a,b,c,d=m
        neg=lambda t: wtimes((1,1),t)
        r=invert(wplus(wtimes(a,d),neg(wtimes(b,c))))
        return tuple(wtimes(j,r) for j in (d,neg(b),neg(c),a))
    I=((1,0),(0,0),(0,0),(1,0))
    I7=tuple(tuple(int(i==j) for j in range(7)) for i in range(7))
    check(image(*I)==I7)
    seen=set()
    for m in product(W,repeat=4):
        (u,_),(v,_),(w,_),(t,_)=m
        if f(u,t)==f(v,w): continue
        mi=inv(m)
        check(product_matrix(m,mi)==I)
        A=image(*m)
        check(A not in seen and times7(A,image(*mi))==I7)
        seen.add(A)
    check(len(seen)==46080)
    rnd=Random(13981)
    for _ in range(2000):
        m,n=[tuple(rnd.choice(W) for _ in range(4)) for i in range(2)]
        check(times7(image(*m),image(*n))==image(*product_matrix(m,n)))
    print("Witt W2(F4): 256 additions and 256 products agree with (Z/4)[t]/(t^2+t+1)")
    print("All 46080 GL2(W2(F4)) images in GL7(F4) are distinct with correct inverse")
    print("2000 further exact products, including singular matrices, passed")

if __name__=='__main__':
    all_matrices()
    witt()

