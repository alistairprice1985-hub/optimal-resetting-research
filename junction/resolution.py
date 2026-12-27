"""Rigorous rational intervals for the two-density example. Python 3.10+."""
from fractions import Fraction as Q
from math import factorial

class Box:
    def __init__(self,a,b=None):
        self.lo,self.hi=Q(a),Q(a if b is None else b)
        if self.lo>self.hi: raise ValueError("reversed interval")
    def __add__(self,b):
        b=box(b)
        return Box(self.lo+b.lo,self.hi+b.hi)
    __radd__=__add__
    def __neg__(self): return Box(-self.hi,-self.lo)
    def __sub__(self,b): return self+(-box(b))
    def __rsub__(self,b): return box(b)+(-self)
    def __mul__(self,b):
        b=box(b)
        t=[u*v for u in (self.lo,self.hi) for v in (b.lo,b.hi)]
        return Box(min(t),max(t))
    __rmul__=__mul__
    def __truediv__(self,b):
        b=box(b)
        if b.lo<=0: raise ValueError("positive divisor required")
        return self*Box(1/b.hi,1/b.lo)
    def __rtruediv__(self,b): return box(b)/self

def box(x):return x if isinstance(x,Box) else Box(x)
def series(t,j):
    t=box(t)
    assert 0<=t.lo<=t.hi<=6
    def partial(z):return sum(z**k/factorial(2*k+j) for k in range(19))
    return Box(partial(t.lo),partial(t.hi)+Q(2*6**19,factorial(38+j)))
def values(x,r):
    x,r=box(x),box(r)
    C,S=series(r,0),series(r,1)
    D,T=series(10*x*x*r,0),series(10*x*x*r,1)
    h=10*x*r*T/D
    dh=h/(2*r)+5*x/(D*D)
    P=(C-1)/r
    g=(C-1)+Q(3,2)*S*h+P*h*h/2
    dg=S/2+Q(3,2)*((C-S)/(2*r)*h+S*dh)+(S/2-P)/r*h*h/2+P*h*dh
    return g/r,(r*dg-g)/(r*r)

def test(name,a,threshold):
    if a.lo<=Q(threshold): raise ArithmeticError((name,float(a.lo),float(a.hi)))
    print(name, "positive, lower endpoint rounded down to units of 1e-10:",a.lo*10**10//1)

if __name__=="__main__":
    l,u=Q('.4899'),Q('.4900')
    x=Box(l,u)
    m=lambda t:Q(1,2)+15*t
    test("slope at zero",Q(1,24)+Q(5,2)*x-50*x*x*x+25*x*x,"1.38")
    test("negative slope at one",-values(x,1)[1],".16")
    test("positive slope at two",values(x,2)[1],".08")
    a,b=Q('1.62471'),Q('1.62472')
    v,w=values(l,a)
    test("negative slope at left bracket",-w,".000001")
    test("positive slope at right bracket",values(l,b)[1],".000001")
    test("left length, positive gap",a*v/b-m(l),".00047")
    test("right length, negative gap",m(u)-values(u,Q('1.625'))[0],".00067")
    test("barrier margin",values(l,Q(1,3))[0]-Q(102,100)*m(u),".0095")
    D=series(10*l*l,0)
    test("length derivative margin",15-10*(Q(3,2)*series(2,1)+(series(2,0)-1)*Q(9,4))/(D*D),"7")
