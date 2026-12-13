#!/usr/bin/env python3
"""Finite adversarial tests for the linear growth manuscript. Standard library only.
Technical work by ChatGPT/Codex. Directed by Willy Nilsson.
These checks do not prove an asymptotic formula.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import comb, prod
from random import Random

def insist(b):
    if not b:
        raise AssertionError("an exact check failed")

def heis(a,b,p=0):
    x,y,z=a
    u,v,w=b
    t=x+u,y+v,z+w+x*v
    return tuple(i%p for i in t) if p else t

def i3(a,p=0):
    x,y,z=a
    t=-x,-y,x*y-z
    return tuple(i%p for i in t) if p else t

def ordered():
    e=(0,0,0)
    A=(1,0,0)
    B=(0,1,0)
    tested=0
    cases=[]
    for p in (2,3,5):
        h=lambda a,b: heis(a,b,p)
        inv=lambda a: i3(a,p)
        G=list(product(range(p),repeat=3))
        X=set(G)
        X.remove((0,0,1))
        if p>2: X.remove((1,1,1))
        d=[[e,A],[e,B,h(B,B)],[e,h(A,B),h(B,A),B],[e,B,B],[e,A,inv(A)]]
        insist(h(A,B)!=h(B,A))
        counts=[[sum(h(x,g) in X for x in X) for g in r[1:]] for r in d]
        insist(min(a for r in counts for a in r)*4 >= 3*len(X))
        E=1
        for sign in product([1,-1],repeat=len(d)):
            ways=Counter({e:1})
            for r,s in zip(d,sign):
                out=Counter()
                for x,a in ways.items():
                    for y in r:
                        out[h(x,y if s==1 else inv(y))]+=a
                ways=out
            insist(sum(ways.values())==prod(map(len,d)))
            E=max(E,max(ways.values()))
            tested+=sum(ways.values())
        # Integer powers verify the logarithmic row argument without logarithms.
        f={x:int(x in X) for x in G}
        J=lambda f: prod(f[x] for x in X)
        for r,cs in reversed(list(zip(d,counts))):
            m=len(r)
            rows=[]
            for sign in [1,-1]:
                r1=r if sign==1 else list(map(inv,r))
                z={x:sum(f[h(x,g)] for g in r1) for x in G}
                for x in X:
                    hit=[h(x,g) for g in r1[1:] if h(x,g) in X]
                    insist(z[x]**m >= f[x]**(m-len(hit))*m**len(hit)*prod(f[y] for y in hit))
                rows.append(z)
            new=max(rows,key=J)
            insist(J(new)**m >= J(f)**m * m**sum(cs))
            f=new
        insist(max(f.values())<=len(X)*E)
        insist((len(X)*E)**8 >= prod(map(len,d))**3)
        cases.append((p,len(X),E))
    print("ordered products (p, set size, largest fibre)",cases,"signed labelled paths",tested)
    # Right overlap under a short move need not survive conjugation by a long prefix.
    F=set(product(range(9),range(9),range(80)))
    H=(300,0,0)
    C=heis(heis(H,B),i3(H))
    good=sum(heis(x,B) in F for x in F)
    bad=sum(heis(x,C) in F for x in F)
    insist(4*good>=3*len(F) and bad==0)
    print("conjugation control",good,bad,"out of",len(F))

# Matrices below are unitriangular. Store only entries strictly above the diagonal.
# The coefficient ring for the symbolic tests is a Laurent polynomial ring.
class Coeff:
    def __init__(self,numvars,p=0):
        self.n=numvars
        self.p=p
        self.o=(0,)*numvars
        self.one={self.o:1}
    def add(self,*xs):
        r={}
        for x in xs:
            for a,c in x.items():
                k=r.get(a,0)+c
                k=k%self.p if self.p else k
                if k: r[a]=k
                else: r.pop(a,None)
        return r
    def times(self,x,y):
        r={}
        for a,c in x.items():
            for b,d in y.items():
                e=tuple(i+j for i,j in zip(a,b))
                r[e]=r.get(e,0)+c*d
        return self.add(r)
    def mon(self,*exps,c=1):
        insist(len(exps)==self.n)
        return self.add({tuple(exps):c})
    def scale(self,k,x):
        return self.add({a:c*k for a,c in x.items()})
    def minus(self,x,y):
        return self.add(x,self.scale(-1,y))
    def mult(self,a,b):
        r={ij:self.add(a.get(ij,{}),b.get(ij,{})) for ij in a.keys()|b.keys()}
        for (i,j),x in a.items():
            for (k,l),y in b.items():
                if j==k: r[i,l]=self.add(r.get((i,l),{}),self.times(x,y))
        return {ij:x for ij,x in r.items() if x}
    def word(self,*mats):
        r={}
        for g in mats: r=self.mult(r,g)
        return r
    def inv(self,g):
        t={}
        # If I+D is the current inverse approximation, replace D by -X-XD.
        h={ij:self.scale(-1,x) for ij,x in g.items()}
        for _ in range(max((j for i,j in g),default=0)+1):
            t=self.matrix_diff(self.mult(h,t),t)
        insist(not self.mult(t,g) and not self.mult(g,t))
        return t
    def matrix_diff(self,g,h):
        t={ij:self.minus(g.get(ij,{}),h.get(ij,{})) for ij in g.keys()|h.keys()}
        return {ij:x for ij,x in t.items() if x}
    def comm(self,g,h):
        return self.word(g,h,self.inv(g),self.inv(h))
    def power(self,g,n):
        if n<0:return self.power(self.inv(g),-n)
        r={}
        while n:
            if n&1:r=self.mult(r,g)
            n//=2
            g=self.mult(g,g)
        return r
    def diag(self,g,d):
        # d is a list of exponent vectors for the diagonal monomials.
        return {(i,j):self.times(x,self.mon(*(u-v for u,v in zip(d[i],d[j]))))
                for (i,j),x in g.items()}

def nested():
    num=0
    for p in (0,2,3):
        for c in range(1,5):
            R=Coeff(2*c,p)
            for exps in product(range(2),repeat=2*c):
                for a in ((-2,1,3) if p==0 else (1,)):
                    mats=[]
                    for i in range(c):
                        step={(i,i+1):R.one}
                        if not i: step=R.power(step,a)
                        diag=[tuple((exps[t] if t//2==i and j<=i else 0)
                              for t in range(2*c)) for j in range(c+1)]
                        mats.append(R.diag(step,diag))
                    u=mats[0]
                    for v in mats[1:]:u=R.comm(u,v)
                    insist(u=={(0,c):R.mon(*exps,c=a)})
                    num+=1
    print("nested commutators with independent exponent coordinates",num)

def recover():
    """No pure single-ray lift is assumed. The two brackets share a central entry.
    The second uses only powers of z=x*y. Earlier terms cannot be discarded per
    digit. A whole residual product has only a one-dimensional band of exponents.
    """
    for p in (0,2,3):
        R=Coeff(2,p)
        A={ij:R.one for ij in ((0,1),(1,3),(0,2),(2,3))}
        X,Y=R.mon(1,0),R.mon(0,1)
        diag=lambda q:[(q,q),(0,q),(-q,-q),(0,0)]
        def C(q,r,a):
            left=R.diag(R.power(A,a),diag(q))
            right=R.diag(A,diag(r))
            val=R.comm(left,right)
            insist(set(val).issubset({(0,3)}))
            actual=val.get((0,3),{})
            target=R.minus(R.mon(q,r),R.mon(r,q))
            resid=R.minus(R.mon(2*q-r,2*q-r),R.mon(2*r-q,2*r-q))
            insist(actual==R.scale(a,R.add(target,resid)))
            return actual,R.scale(a,resid)
        for q,r in product(range(-4,5),repeat=2):
            for a in range(5):
                c0,e0=C(q,r,a)
                c1,e1=C(q+1,r,a)
                got=R.minus(R.minus(c1,e1),R.times(Y,R.minus(c0,e0)))
                insist(got==R.scale(a,R.times(R.minus(X,Y),R.mon(q,r))))
        keys=list(product(range(3),repeat=2))
        words=[(C(q,r,1),C(q+1,r,1)) for q,r in keys]
        freeze=lambda f:tuple(sorted(f.items()))
        count,closures,channels=set(),set(),set()
        for bits in product(range(2),repeat=len(keys)):
            coeff=[s*(-1 if j%3==1 else 1) for j,s in enumerate(bits)]
            combine=lambda l,d:R.add(*(R.scale(a,w[l][d]) for a,w in zip(coeff,words)))
            u,e=combine(0,0),combine(0,1)
            v,h=combine(1,0),combine(1,1)
            insist(all(i==j for i,j in e) and all(i==j for i,j in h))
            out=R.minus(R.minus(v,h),R.times(Y,R.minus(u,e)))
            want=R.add(*(R.mon(q,r,c=a) for (q,r),a in zip(keys,coeff)))
            insist(out==R.times(R.minus(X,Y),want))
            count.add(freeze(out))
            closures.add(freeze(u))
            channels.add((freeze(u),freeze(v)))
        insist(len(count)==512 and len(closures)<512)
        print("mixed brackets (p, one uncorrected channel, two, recovered)",p,len(closures),len(channels),len(count))

def twists():
    n=0
    for p in (0,2,3,5):
        R=Coeff(2,p)
        E={(0,1):R.one}
        N={(1,2):R.one}
        for q in range(-10,11):
            diag=[(q,0),(q,0),(0,0)]
            h=R.power(E,q)
            y=R.word(h,R.diag(N,diag),R.inv(h))
            insist(y[1,2]==R.mon(q,0) and y.get((0,2),{})==R.mon(q,0,c=q))
            if p and q%p==0: insist(h=={})
            if not p:
                f=lambda j:R.mon(j,0,c=j)
                insist(R.minus(f(q+1),R.times(R.mon(1,0),f(q)))==R.mon(q+1,0))
            n+=1
        if p:
            # The derivative of the Frobenius term vanishes. The group commutator survives.
            for q,r in product(range(-3,4),repeat=2):
                u=R.diag({(0,1):R.one,(2,3):R.one},[(q,0),(0,0),(q*p,0),(0,0),(0,0)])
                v={(3,4):R.mon(0,r)}
                insist(R.comm(u,v)=={(2,4):R.mon(p*q,r)})
                insist(not R.comm({(0,1):u[0,1]},v))
                n+=1
    print("unipotent twists and Frobenius controls",n)

# Integer unitriangular matrices for the independent collection check.
def collect_check():
    rng=Random(81)
    R=Coeff(0)
    cases=swaps=0
    for dim in range(3,8):
        for trial in range(36):
            mats=[]
            for _ in range(18):
                i=rng.randrange(dim-1)
                j=rng.randrange(i+1,dim)
                mats.append((1,(i,j),{(i,j):R.mon(c=rng.choice((-2,-1,1,2)))}))
            want=R.word(*(x[2] for x in mats))
            # Sort by weight, then type. Equal types retain their order.
            while True:
                k=next((k for k in range(len(mats)-1) if mats[k][:2]>mats[k+1][:2]),None)
                if k is None:break
                a,b=mats[k:k+2]
                z=R.comm(a[2],b[2])
                extra=[]
                if z:
                    insist(all(j-i>=a[0]+b[0] for i,j in z))
                    # Nested types use a uniform text encoding.
                    extra=[(a[0]+b[0],repr((a[1],b[1])),z)]
                mats[k:k+2]=extra+[b,a]
                swaps+=1
            insist(R.word(*(x[2] for x in mats))==want)
            cases+=1
    print("noncommutative collection cases",cases,"inverted neighbour swaps",swaps)

def nilpotents():
    count=0
    for p in (0,4,8,9):
        R=Coeff(0,p)
        # Work with (1+T)^a in a truncated algebra with T^5=0.
        T={(i,i+1):R.one for i in range(4)}
        for a in range(-40,41):
            b=lambda j:comb(a,j) if a>=0 else (-1)**j*comb(j-1-a,j)
            target={(i,j):R.mon(c=b(j-i)) for i in range(5) for j in range(i+1,5)}
            insist(R.power(T,a)=={ij:v for ij,v in target.items() if v})
            count+=1
    # Reduction at the associated prime can lose genuine module values.
    for p in (2,3,5,7):
        R=Coeff(1,p*p)
        v=R.mon(3,c=p)
        insist(v and R.scale(p,v)=={} and all(a%p==0 for a in v.values()))
    print("truncated binomial and mixed characteristic controls",count,4)

def extension():
    # Integral Heisenberg group with abelian, nonsplit quotient.
    S=[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0)]
    section=lambda x,y:(x,y,x*y)
    tested=0
    for letters in product(S,repeat=7):
        x=y=area=0
        h=(0,0,0)
        for s in letters:
            h=heis(h,s)
            t=heis(section(x,y),s)
            u,v,_=t
            coc=heis(t,i3(section(u,v)))
            insist(coc==(0,0,-s[0]*y))
            x,y=u,v
            area+=coc[2]
        insist(heis((0,0,area),section(x,y))==h)
        tested+=1
    print("nonsplit section words",tested)

def profiles():
    # Check recurrence for an even-period walk, also the log exponent algebra.
    n=48
    f=[Q(int(i==0)) for i in range(n)]
    P=lambda v:[(v[i-1]+v[(i+1)%n])/2 for i in range(n)]
    norm=lambda v:sum(x*x for x in v)
    energy=lambda v:norm(v)-norm(P(v))
    for j in range(128):
        u=norm(f)
        g=[max(x-u/4,Q(0)) for x in f]
        insist(sum(f)==1 and 4*norm([x-y for x,y in zip(f,g)])<=u)
        insist(norm(g)>=u/4 and energy(g)<=energy(f))
        insist(all(x==0 for i,x in enumerate(f) if (i-j)%2))
        f=P(f)
    for a,b in [(0,1)]+[(r,s) for r in range(1,14) for s in (0,1)]:
        u,v=Q(1,a+2),Q(-b,a+2)
        insist((a*u,a*v+b)==(1-2*u,-2*v)==(Q(a,a+2),Q(2*b,a+2)))
    print("period-two truncations",128,"rate balances",27)


def limits():
    # Orders encoded by a lexicographic pair (R exponent, log exponent).
    def rates(r,d,characteristic):
        if characteristic: return (d,0)
        return (d,1) if r==d else (d+1,0)
    def bound(m,q,t,characteristic):
        h=q*(m-1)
        if characteristic:return (min(h,t),0)
        return (h,1) if t>=h else (t+1,0)
    tested=0
    for m,q,t,p in product(range(2,8),range(1,9),range(14),(0,2,3)):
        if p and not t: continue
        h=q*(m-1)
        u=bound(m,q,t,p)
        v=bound(m,min(q,2),t,p)
        insist(u==max(rates(r,d,p) for r in range(h+1) for d in range(min(t,r)+1)))
        insist(v==min(u,(2*(m-1),int(p==0))))
        insist(u==rates(h,min(t,h),p))
        tested+=1
    print("extremal rank and field parameter tests",tested)

if __name__=="__main__":
    ordered()
    nested()
    recover()
    twists()
    collect_check()
    nilpotents()
    extension()
    profiles()
    limits()
    print("PASS. These are exact finite checks only.")

