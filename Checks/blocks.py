"""Exact finite checks for the two cubic examples and the small-rank calculation.
Standard Python 3, no downloads. ChatGPT/Codex, directed by Willy Nilsson.
The two example groups were proposed by Claude. No asymptotic inference.
"""
from fractions import Fraction as F
from itertools import product
from random import Random

def add(*args):
    out={}
    for s in args:
        for i,v in s.items():
            out[i]=out.get(i,0)+v
    return {i:v for i,v in out.items() if v}
def neg(a):
    return {i:-v for i,v in a.items()}
def mul(a,b):
    out={}
    for (i,j),s in a.items():
        for (u,v),t in b.items():
            k=(i+u,j+v)
            out[k]=out.get(k,0)+s*t
    return {i:v for i,v in out.items() if v}
def mono(t=1,i=0,j=0):
    return {(i,j):F(t)}
def rev(m):
    ((i,j),a),=m.items()
    return mono(1/a,-i,-j)
O={}; I=mono()
def upper(a=I,b=I,u=O,v=O,w=O):
    return ((a,u,w),(O,b,v),(O,O,I))
Id=upper()
def mm(X,Y):
    # Full matrix multiplication, independent of the update under test.
    return tuple(tuple(add(*(mul(X[i][k],Y[k][j]) for k in range(3)))
                 for j in range(3)) for i in range(3))
def run(word):
    x=Id
    for g in word:
        x=mm(x,g)
    return x
def trans(s,t):
    return upper(u=t) if s==0 else upper(v=t)
def diag(a,b):
    return (upper(a,b),upper(rev(a),rev(b)))
def gens(f):
    d=([diag(mono(2),mono(2,-1)),diag(mono(3),mono(3,-1)),diag(mono(5,0,1),mono(5))]
       if f else [diag(mono(2,1),mono(2)),diag(mono(1,0,1),I)])
    return d+[(trans(i,I),trans(i,neg(I))) for i in range(2)]
def word(g,z):
    return [g[i][int(n<0)] for i,n in enumerate(z) for _ in range(abs(n))]
def inv(g,z):
    return word(g,[-x for x in z])
def conj(g,z,i,s):
    return word(g,z)+[trans(i,mono(s))]+inv(g,z)
def check():
    rng=Random(62023)
    seen=set()
    for f in (False,True):
        g=gens(f)
        assert all(mm(a,b)==mm(b,a)==Id for a,b in g)
        for _ in range(240):
            a,b,c,d,e=[rng.randrange(-5,6) for _ in range(5)]
            z=(a,0,b) if f else (a,b)
            w=(c,d,e) if f else (c,0)
            coef=(mono(F(2)**c*F(3)**d*F(5)**e,a-c-d,b) if f
                  else mono(F(2)**c,a,b))
            elem=run(conj(g,z,0,1)+conj(g,w,1,1)+conj(g,z,0,-1)+conj(g,w,1,-1))
            assert elem==upper(w=coef)
        print(('H1' if f else 'Gprime'), '240 signed-exponent commutators passed')
        for _ in range(500):
            blocks=[[rng.choice(rng.choice(g)) for _ in range(rng.randint(1,10))]
                    for _ in range(rng.randint(2,10))]
            m=[run(x) for x in blocks]
            target=run(sum(blocks,[]))
            assert run(m)==target
            # A finite set of retained corrections. Others are revealed in full.
            tag=[]
            err=O
            prefix=I
            clean=[]
            raw=O
            for b0 in m:
                a,u,w=b0[0]; b,v=b0[1][1:]
                t=w if len(w)<=1 and all(abs(i)+abs(j)<=1 and abs(k)<=4 and k.denominator<=5
                       for (i,j),k in w.items()) else O
                z=add(w,neg(t))
                if w: seen.add(('retained' if t else 'revealed',f))
                tag.append(upper(a,b,u,v,z))
                clean.append(upper(a,b,u,v))
                err=add(err,mul(prefix,t))
                raw=add(raw,mul(prefix,w))
                prefix=mul(prefix,a)
            assert mm(upper(w=err),run(tag))==target
            assert mm(upper(w=raw),run(clean))==target
        print(('H1' if f else 'Gprime'), '500 independent dense-matrix product comparisons passed')
    assert len(seen)==4

def rank_2():
    # Exhaust all ordered pairs of maps F2^3 -> F2^4 with each rank <=2.
    # A matrix is encoded by its values on the three coordinate vectors.
    def image(a,b,c):
        return frozenset((0,a,b,c,a^b,b^c,a^c,a^b^c))
    def ker(a,b,c):
        return sum(1<<i for i in range(1,8)
                   if (a if i&1 else 0)^(b if i&2 else 0)^(c if i&4 else 0)==0)
    maps=[(v,image(*v),ker(*v)) for v in product(range(16),repeat=3) if len(image(*v))<=4]
    valid=full=reject=0
    for (a,b,c),s,h in maps:
        for (x,y,z),t,k in maps:
            if h&k: continue
            if len(image(a^x,b^y,c^z))>4:
                reject+=len(s)==len(t)==4 and len(s&t)==1
                continue
            valid+=1
            r=len(s)*len(t)//len(s&t)
            assert r<=8
            full+=r==8
    print(len(maps),'maps of rank <=2;',len(maps)**2,'ordered pairs')
    print(valid,'pairs with zero joint kernel and difference of rank <=2;',full,'attain rank 3')
    print(reject,'rank 4 examples when the outer-ratio hypothesis is dropped')
    assert valid>full>0 and reject>0

if __name__=='__main__':
    check()
    rank_2()
