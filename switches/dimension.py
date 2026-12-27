"""Checks of the sharp dimension threshold in dimension.tex.

The random curvature tests are exact-rational tests at sample arguments.
The inverse tests solve actual path equations at high precision, and are
numerical (including their polynomial residual sign checks).
"""
from fractions import Fraction
from random import Random
from pathlib import Path
from runpy import run_path
import mpmath as mp

code=run_path(str(Path(__file__).with_name('test.py')))
mul,add,div,val,certify=[code[k] for k in ('mul','add','div','val','certify_sign')]
mp.mp.dps=150
Q=mp.mpf


def rational_check():
    from sympy import Matrix, Rational, eye, ones
    rng=Random(2676)
    tested=0
    for n in range(2,8):
        for _ in range(30):
            A=Matrix(n,n,lambda i,j: 0 if i==j else -rng.randrange(0,5))
            kill=[rng.randrange(5) for j in range(n)]
            for i in range(n):
                A[i,i]=kill[i]+1-sum(A.row(i))
            weights=[rng.randrange(6) for j in range(n-1)]+[1]
            p=Matrix([weights])/sum(weights)
            k=A*ones(n,1)
            for r in [Rational(1,10),Rational(1),Rational(5),Rational(100)]:
                R=(A-k*p+r*eye(n)).inv()
                v=R*k
                g=(p*v)[0]
                m=(p*R*v)[0]/g
                var=2*(p*R*R*v)[0]/g-m*m
                assert g>0 and m>0 and var>0
                if m*r<1:
                    assert (n-1)*var>=m*m
                    tested+=1
    assert tested>100
    print("Exact rational tests with h*r<1:",tested)


def bisect(f,lo,hi):
    lo,hi=Q(lo),Q(hi)
    assert f(lo)<0<f(hi)
    for _ in range(350):
        m=(lo+hi)/2
        if f(m)<0: lo=m
        else: hi=m
    return (lo+hi)/2


def actual(rates,back,weights):
    # Killing at 0, states indexed from the target. Maintain the
    # actual polynomial basis of absorption transforms, no rare-limit formula.
    n=len(rates)
    D=[[] for _ in range(n)]+[[Q(1)]]
    for i in reversed(range(n)):
        b=back if i+1<n else Q(0)
        D[i]=mul(D[i+1],[rates[i]+b,1])
        if b:
            D[i]=add(D[i],D[i+2],-b*rates[i+1])
    A=[Q(0)]
    product=Q(1)
    for i,a in enumerate(rates):
        product*=a
        A=add(A,D[i+1],product*weights[i])
    return A,add(D[0],A,-1)[1:]


def equation(A,B,r,C):
    f,g=val(A,r)
    u,v=val(B,r)
    return g/f-v/u-C/(1+C*r)


def trial(L):
    C=Q(3)
    D=(L+2)/4
    assert C>D>0
    n=int(1/L)+2
    if L>1:
        c=bisect(lambda c:(c/D-4)/(2+c)**2-(c/C-1)/(1+c)**2,4*D,100)
        u=(c/C-1)/(1+c)**2
        a=u+1+Q('1e-6')
        rates=[a,u*c/a]
        back=c+u+1-a-u*c/a
        p=[(u+1)/a,1-(u+1)/a]
        A,B=actual(rates,back,p)
    else:
        m=n-1
        if L==1:
            start=[Q(3),Q('1e-20')]
        else:
            u=bisect(lambda b:1/(1+L/4)-b/(1+b/4)-(1-b)/(1+(1-b)/4/(m-1)),
                     Q(1)/m,1)
            start=[4/u-1,4*(m-1)/(1-u)-1]
        small=Q('1e-20')
        back=small**5
        p=[back/n]*n
        p[-1]+=(1-back)*(1-small)
        p[-2]+=(1-back)*small
        def evaluate(a,b):
            rates=[a]+([1/b] if L==1 else [b]*(m-1))+[small**2]
            A,B=actual(rates,back,p)
            return rates,A,B
        def f(a,b):
            _,A,B=evaluate(a,b)
            return equation(A,B,Q(1),C),equation(A,B,Q(2),D)
        root=mp.findroot(f,start,maxsteps=20,tol=Q("1e-130"))
        rates,A,B=evaluate(*root)
    assert min(rates)>0 and back>0 and min(p)>0 and abs(sum(p)-1)<Q("1e-135")
    assert len(rates)==n
    errors=[]
    for r,c in [(Q(1),C),(Q(2),D)]:
        errors.append(abs(equation(A,B,r,c)))
        assert errors[-1]<Q("1e-90")
        h=val(A,r)[0]/val(B,r)[0]/(1+c*r)
        gap=add(mul(B,[h,c*h]),A,-1)
        for _ in range(2):
            gap,rem=div(gap,-r)
            assert abs(rem)<Q('1e-85')*max(map(abs,gap))
        certify(gap,depth=50)
    print("L",mp.nstr(L,15),"states",n,"stationarity residual",mp.nstr(max(errors),3),flush=True)


if __name__=='__main__':
    for L in [Q(2),Q(1),Q('0.9999999999'),Q('0.500000001'),Q(1)/2,Q(1)/3,Q(1)/5,Q(1)/7]:
        trial(L)
    rational_check()
