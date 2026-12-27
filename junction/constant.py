"""Exact rational checks for constant.tex. No external imports."""
from fractions import Fraction as F
from math import factorial as fac


def check(test):
    if not test:
        raise ArithmeticError("failed rational check")


def params(x):
    return x+F(6,5), x-F(6,5), x+F(49,50)


def coefficient(x,n):
    a,d,m = params(x)
    k = 2*n
    return (3*(a+1)**k+(d+1)**k+(d+F(1,5))**k-(a+F(1,5))**k
            -2*(a**k+d**k)-2*m*k*(k-1)*(a**(k-2)+d**(k-2)))


def cosh_bounds(v):
    check(abs(v)<=2)
    s = sum(v**(2*i)/fac(2*i) for i in range(11))
    return s,s+F(2*2**22,fac(22))


def gap(x,z):
    a,d,m = params(x)
    lo,hi = F(0),F(0)
    for weight,arg in [(3,a+1),(1,d+1),(1,d+F(1,5)),(-1,a+F(1,5)),
                       (-2*(1+m*z*z),a),(-2*(1+m*z*z),d)]:
        v,w=cosh_bounds(z*arg)
        lo += min(weight*v,weight*w)
        hi += max(weight*v,weight*w)
    return lo,hi


left,right = F(1),F(21,20)
check(coefficient(right,2)==F(239,1250))
check(coefficient(left,3)==F(319896,15625))
# Compare polynomial identities of degree at most four at five arguments.
for x in map(F,range(5)):
    check(coefficient(x,1)==0)
    check(coefficient(x,2)==-32*x**3+F(5456,125)*x-F(5372,625))
u,v,w=F(9,13),F(1,16),F(49,65)
bound=3-w**8-2*(u**8+v**8)-2*F(203,100)*56*(u**6+v**6)/F(16,5)**2
check(bound>F(1,3))
check(F(10*9,8*7)*u**2<1)
lo,hi=gap(right,F(1,2))
print("gap bounds:",lo,hi)
print("outward in 1e-9 units:",lo*10**9//1,-(-hi*10**9//1))
check(F(-297362,10**9)<lo<hi<F(-297361,10**9))


# Narrow rational bracket for coexistence, using J = G / r^2.
# C_n/(2n)! controls the whole half-line through strict convexity.
def majorant(n):
    return F(100*(2*n)**4*16**n, fac(2*n))


def jet(x, r, order=30):
    c = [coefficient(x,n)/fac(2*n) for n in range(2,order+1)]
    j = sum(v*r**i for i,v in enumerate(c))
    jp = sum(i*v*r**(i-1) for i,v in enumerate(c) if i)
    return j, jp


x0 = F("1.04847728792026217864686294")
x1 = x0+F(1,10**26)
r0 = F("0.279148266399014")
r1 = r0+F(1,10**15)
test = F("0.27914826639901447472832216")
E = 2*majorant(31)
L = coefficient(x0,4)/fac(8)
check(L>0 and E<F(1,10**37))
value,slope = jet(x0,test)
check(value-E > (abs(slope)+E)**2/(4*L))
check(jet(x1,test)[0]+E < 0)
perturb = (x1-x0)*sum(majorant(n) for n in range(2,31))+E
check(jet(x0,r0)[1]+perturb < 0)
check(jet(x0,r1)[1]-perturb > 0)
print("certified x_* between",x0,x1)
print("certified r_* between",r0,r1)
