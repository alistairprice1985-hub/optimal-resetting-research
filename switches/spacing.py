"""Numerical and symbolic checks of the two-observation claims.

All level comparisons below are diagnostics on samples, not proofs over
the half-line. The proofs in the text use compactness and quadrature.
"""
import mpmath as mp
from sympy import symbols, factor, simplify, diff

mp.mp.dps=90
Q=mp.mpf

def identities():
    m,h,n=symbols("m h n",positive=True)
    leftover=m*m/n+(m-h)**2-(2*h*m-h*h)/(n-1)
    assert simplify(leftover-((n-1)*m-n*h)*((n+1)*m-n*h)/(n*(n-1)))==0
    s,c,a,p=symbols("s c a p",positive=True)
    G=c/((s+c)*(1+a*s))
    u=G*(1+(1-p)*p/(s+p*p))
    slope=factor(-diff(u,s)/(u*(1-p*u)))
    base={a:0,p:0}
    for z,expected in [(a,1),(c,-1/(s+c)**2),(p,1/s**2+c/(s+c)**2)]:
        assert simplify(diff(slope,z).subs(base)-expected)==0
    print("Dispersion factorization and seam derivatives checked symbolically")


def sharp_three():
    c,d=Q(100000),Q(25000)
    p=Q("0.1")
    far=Q("1e6")

    def ff(a,w,s):
        t,u,v=(mp.exp(-s*x) for x in [a,1,far])
        return (p*(1-w)*t+p*w*u+(1-p)*v,
                p*(1-w)*a*t+p*w*u+(1-p)*far*v)

    def residual(a,w):
        out=[]
        for r,k in [(Q(1),c),(Q(2),d)]:
            f,h=ff(a,w,r)
            out.append(h-2*f*(1-f)/(r+k*r**3))
        return tuple(out)
    a,w=mp.findroot(residual,(Q("4e-6"),Q("4e-5")))
    assert 0<a<1 and 0<w<1 and max(map(abs,residual(a,w)))<Q("1e-80")
    def value(r,k):
        z=ff(a,w,r)[0]
        return z*r*r/((1-z)*(1+k*r*r))
    for s,k in [(Q(1),c),(Q(2),d)]:
        h=value(s,k)
        assert mp.diff(lambda y:value(y,k),s,2)<0
        for i in range(-1300,1301):
            assert value(10**(Q(i)/100),k)<h+Q("1e-75")
    print("Three sites at costs 100000, 25000: distances",
          mp.nstr(a,18),1,int(far),"weights",
          mp.nstr(p*(1-w),18),mp.nstr(p*w,18),mp.nstr(1-p,18))


def compression():
    old=[("0.3","0.4"),("0.5","0.1"),("2","0.25"),("2.2","0.25")]
    old=[(Q(x),Q(y)) for x,y in old]
    def F(points,s,order):
        return sum(p*x**order*mp.exp(-x*s) for x,p in points)

    def new(a,b,p,q):
        return [(a,p),(b,q),(Q(4),1-p-q)]
    def residual(a,b,p,q):
        points=new(a,b,p,q)
        return tuple(F(points,s,j)-F(old,s,j) for s in [Q(1),Q(2)] for j in [0,1])
    root=mp.findroot(residual, [Q(".33"),Q("2"),Q(".5"),Q(".49")],maxsteps=50)
    points=new(*root)
    assert min(min(e) for e in points)>0
    assert max(map(abs,residual(*root)))<Q("1e-75")
    for i in range(1,1001):
        s=Q(i)/50
        if s!=1 and s!=2:
            assert F(old,s,0)>F(points,s,0)
    print("Four-to-three-site compression, double contacts at 1 and 4:",
          [(mp.nstr(x,10),mp.nstr(y,10)) for x,y in points])


if __name__=="__main__":
    identities()
    sharp_three()
    compression()
