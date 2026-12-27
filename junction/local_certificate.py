"""Independent rational certificates for nonglobal wells on a Y.

Run Python 3 without -O. No imports outside the standard library.
See local-finite.md for the model and analytic inequalities.
"""
from fractions import Fraction as F
from math import factorial


def interpolate(n):
    """X sum_j j (U_j-U_{j+1}) X^(j-1) has alternating values +/-1."""
    xs = [F(3, 4) - F(i, 2 * (n - 1)) for i in range(n)]
    targets = [(-1)**(i + 1) for i in range(n)]
    coeff = [F(0)] * n
    for i, x in enumerate(xs):
        poly = [F(targets[i], 1) / x]
        for j, y in enumerate(xs):
            if j == i:
                continue
            new = [F(0)] * (len(poly) + 1)
            for k, a in enumerate(poly):
                new[k] -= y * a / (x - y)
                new[k + 1] += a / (x - y)
            poly = new
        for k, a in enumerate(poly):
            coeff[k] += a
    U = [F(0)] * (n + 1)
    for k in reversed(range(n)):
        U[k] = U[k + 1] + coeff[k] / (k + 1)
    for x, s in zip(xs, targets):
        assert sum((k + 1)*(U[k] - U[k+1])*x**(k + 1) for k in range(n)) == s
    return xs, targets, U[:-1]


def intervals(scale):
    """Integer bounds u/scale <= x <= v/scale with outward rounding."""
    class Interval:
        def __init__(self, value, upper=None):
            if upper is not None:
                assert type(value) == type(upper) == int and value <= upper
                self.lo, self.hi = value, upper
            elif type(value) == Interval:
                self.lo, self.hi = value.lo, value.hi
            else:
                assert isinstance(value, (int, F))
                p = F(value) * scale
                self.lo, self.hi = p // 1, -((-p) // 1)

        def __add__(self, other):
            b = Interval(other)
            return Interval(self.lo + b.lo, self.hi + b.hi)
        __radd__ = __add__

        def __neg__(self):
            return Interval(-self.hi, -self.lo)

        def __sub__(self, other):
            return self + (-Interval(other))

        def __rsub__(self, other):
            return (-self) + other

        def __mul__(self, other):
            a, b = self, Interval(other)
            ps = [i*j for i in (a.lo, a.hi) for j in (b.lo, b.hi)]
            return Interval(min(ps) // scale, -((-max(ps)) // scale))
        __rmul__ = __mul__

        def reciprocal(self):
            assert self.lo > 0
            return Interval(scale**2 // self.hi, -((-scale**2) // self.lo))

        def __truediv__(self, other):
            return self * Interval(other).reciprocal()

        def __rtruediv__(self, other):
            return Interval(other) * self.reciprocal()

    def hull(a, b):
        assert a <= b
        return Interval(Interval(a).lo, Interval(b).hi)

    return Interval, hull


def certify(n):
    assert n >= 2 and n % 2 == 0
    xs, wanted, U = interpolate(n)
    D = 4*n + 8
    K = 10**(6*D)
    B, L = F(K,4), F(1, 10**(2*D))
    rho, z0 = F(1, 10**D), F(10**(5*D//2), 2)
    assert z0*z0 == B*rho and K*L**3 == 1 and 0 < rho <= F(1, 100)
    assert 0 < n/(2*z0) < L
    assert all(F(99,100) <= 1+rho*u <= F(101,100) for u in U)
    # Global uniqueness using equal short arms and B/4 <= w <= 4B.
    assert B/4 >= 1 and 320*L < F(1,4)
    assert F(1,2)+6*B*L < B/256
    scale = 10**(2*D+16)
    _, hull = intervals(scale)

    def tail(t):
        # tau = tanh(t*p). V=(tau-1)/rho, prime denotes d/dp.
        bound = factorial(12)*(2/t)**12
        return hull(-2*bound/rho,0), hull(0,4*t*bound/rho)

    def through(v, dv, u, x):
        # H_out = 1+rho*v, local impedance q=1+rho*u.
        q = 1+rho*u
        margin = 4*rho*abs(u)
        e = hull(x*(1-margin), x*(1+margin))
        de = -q*e
        z = (u-v)*e
        dz = (u-v)*de - dv*e
        den = q+1+rho*(v+z)
        dden = rho*(dv+dz)
        return u-2*q*z/den, -2*q*(dz-z*dden/den)/den

    signs, lower = [], 2*scale
    for x, target in zip(xs, wanted):
        assert F(1,4) <= x <= F(3,4)
        v1, dv1 = tail(z0*L - F(n,2))
        v2, dv2 = tail(z0*L)
        for u in reversed(U):
            v1, dv1 = through(v1, dv1, u, x)
        h1, h2 = 1+rho*v1, 1+rho*v2
        # Path bounds hold on 1/4 <= p=-log(x) <= 2.
        p, A, da_rho = hull(F(1,4),2), hull(1,1+4*rho), hull(0,F(1,2))
        S, ds = hull(1,2), hull(0,1)
        derivative = (
            da_rho*(h1*h2 + 2/B) + A*(dv1*h2 + dv2*h1)
            + ((ds/p-S/(p*p))*(4*h1+2*h2) + rho*S/p*(4*dv1+2*dv2))/(rho*z0)
        )
        margin = (target*derivative).lo
        assert 100*margin > 49*scale
        lower = min(lower, margin)
        signs.append('+' if derivative.lo > 0 else '-')
    print(f"n={n}  K=10^{6*D}  L=10^-{2*D}  K*L^3=1  "
          f"dM signs={''.join(signs)}  margin>={1000*lower//scale}/1000"
          f" (interval test >49/100)  nonglobal local minima>={n//2}")
    return lower


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Enable assertions")
    for count in (2, 4, 8, 16, 24, 32):
        certify(count)

