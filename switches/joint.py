"""Exact-rational enclosures for the joint price/rate prescription.

Run python3 joint.py or python3 joint.py 7 1/2 2 11 --zero 1.
The path depends only on N and the envelope of the prices and rates.
Weights are enclosed at a common algebraic root, not rounded independently.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from fractions import Fraction as Q
from math import prod


def add(a, b, f=1):
    return [(a[i] if i < len(a) else 0) + f * (b[i] if i < len(b) else 0)
            for i in range(max(len(a), len(b)))]


def times(a, b):
    out = [Q(0)] * (len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] += x*y
    return out


def value(p, x):
    y = Q(0)
    for a in reversed(p):
        y = x*y+a
    return y


@dataclass(frozen=True)
class Box:
    lo: Q
    hi: Q

    def __add__(self, z):
        if not isinstance(z, Box):
            z = Box(z, z)
        return Box(self.lo+z.lo, self.hi+z.hi)

    def __mul__(self, z):
        if not isinstance(z, Box):
            z = Box(z, z)
        a, b, c, d = (x*y for x in (self.lo,self.hi) for y in (z.lo,z.hi))
        return Box(min(a,b,c,d), max(a,b,c,d))


def system(rates, back):
    """Rates toward the target, from the adjacent state to the farthest.
    D is the determinant of the tridiagonal resolvent.  The numerator for
    state i is the product of its forward rates times the suffix minor.
    """
    n = len(rates)
    d = [[Q(1)] for _ in range(n+1)]
    for i in reversed(range(n)):
        b = back if i < n-1 else Q(0)
        d[i] = times([rates[i]+b, Q(1)], d[i+1])
        if b:
            d[i] = add(d[i], d[i+2], -b*rates[i+1])
    basis = [[v*prod(rates[:i+1]) for v in d[i+1]] for i in range(n)]
    assert all(row[0] == d[0][0] for row in basis)
    return d[0], basis


def weights(H, basis, x):
    # A = x H(r)/(r+x). Synthetic division is exact at every admissible
    # root x; polynomial remainder H(-x) vanishes by its definition.
    n = len(basis)
    a = [None]*n
    q = Box(Q(0),Q(0))
    for j in reversed(range(n)):
        q = (x*q)*(-1)+H[j+1]
        a[j] = x*q
    w = []
    for row in basis:
        w.append(a[-1]*(Q(1)/row[-1]))
        a = [z+w[-1]*(-u) for z,u in zip(a[:-1],row[:-1])]
    return w


def path(n, bound):
    assert n >= 2 and bound >= 1
    A = Q((2+2*bound)**(2*n+2))
    eta = A**(-2)
    return [A]+[Q(1)]*(n-2)+[eta],eta**2


def check(c, knots, zero, bound=100, bits=150, padding=None):
    """Supply distinct positive rates and multiplicity 0, 1 or 2 at zero."""
    knots = list(map(Q,knots))
    c = Q(c)
    assert 0<c<=bound and zero in (0,1,2)
    assert len(set(knots)) == len(knots) and all(r>0 for r in knots)
    assert all(r<=bound for r in knots) or c*prod((1+r)**2 for r in knots)<=bound
    n = 2*len(knots)+zero
    rates,back = path(n,bound)
    D,basis = system(rates,back)
    P = [Q(0)]*zero+[Q(1)]
    if padding is not None:
        # Replace the double endpoint by r(r+delta).  Its first derivative
        # at zero is strictly positive precisely when delta is positive.
        delta, expected_sign = padding
        assert zero == 2 and delta >= 0 and knots
        P[1] = delta
    for r in knots:
        P = times(P,[r*r,-2*r,Q(1)])
    # H=(1+Cr)D−CrP.  The degree-(N+1) terms cancel.
    H = add(times(D,[1,c]), [0]+P, -c)
    assert H.pop() == 0
    lo,hi = Q(0),2*rates[-1]
    assert 1>hi*c and value(H,-lo)>0>value(H,-hi)
    for _ in range(bits):
        mid = (lo+hi)/2
        if value(H,-mid)>0:
            lo = mid
        else:
            hi = mid
    assert 0<lo<=hi and value(H,-lo)>0>=value(H,-hi)
    w = weights(H,basis,Box(lo,hi))
    assert all(z.lo>0 for z in w)
    assert sum(z.lo for z in w)<=1<=sum(z.hi for z in w)
    # For the same x, A(0)=D(0) ensures exact unit total. With m=1/x−C
    # and B=(D−A)/r one has (1+Cr)B−mA=CP, so all contacts are exact.
    if padding is not None:
        # U(r)=A(r)/B(r), B=(D-A)/r.  Since the gap is C P/(m B),
        # U''(0) has sign opposite to P[2]B[0]-P[1]B[1].
        def B(j):
            v = Box(D[j+1],D[j+1])
            for wi,row in zip(w,basis):
                if len(row)>j+1:
                    v = v + wi*(-row[j+1])
            return v
        assert B(0).lo>0
        sign = B(0)*(-P[2]) + B(1)*P[1]
        assert (sign*expected_sign).lo>0
    return rates,back,Box(lo,hi),w


def run():
    p = ArgumentParser(description=__doc__)
    p.add_argument("cost", type=Q, nargs="?")
    p.add_argument("knots", nargs="*", type=Q)
    p.add_argument("--zero",type=int,choices=[0,1,2],default=0)
    p.add_argument("--bound",type=int,default=100)
    p.add_argument("--bits",type=int,default=150)
    a = p.parse_args()
    if a.cost is not None:
        path_,back,x,w = check(a.cost,a.knots,a.zero,a.bound,a.bits)
        print("forward", *path_, "reverse",back)
        print("admissible enclosing interval of x=1/(m+C)", x)
        for i,z in enumerate(w):
            print("weight",i,z)
        return
    # Same path at apparently disparate price/rate scales. The product
    # price times the squared (1+rate) factors is fixed.
    for zero in (0,1):
        paths=[]
        for scale in (1,10**10,10**50,10**200):
            knots=[scale,2*scale]
            c=Q(100,prod((1+r)**2 for r in knots))
            paths.append(check(c,knots,zero)[:2])
        assert all(z==paths[0] for z in paths)
    print("Two fixed paths, envelope held at 100, rate scales through 10^200 checked")
    count=0
    for n in range(2,9):
        for zero in ([1] if n%2 else [0,2]):
            k=(n-zero)//2
            for knots in [list(range(1,k+1)),[Q(1,10**j) for j in range(k)],
                          [100-Q(j,10**10) for j in range(k)]]:
                for c in [Q(1,10**15),1,100]:
                    check(c,knots,zero)
                    count+=1
    print(count,"exact price/rate enclosure checks passed")
    paths = [check(7,[1,2],2,padding=pair)[:2] for pair in
             [(Q(0),-1),(Q(1,100),-1),(Q(1,2),1)]]
    assert paths[0] == paths[1] == paths[2]
    print("Same reversible path, price 7, knots 0,1,2: tangent and both strict curvature signs checked")


if __name__=="__main__":
    run()
