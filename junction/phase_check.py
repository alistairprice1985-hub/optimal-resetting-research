"""Certificates and numerical diagnostics for the homogeneous-arm phase diagram.

Run with Python 3.10+ and mpmath. The first block uses fractions only and
proves the uniform contraction estimates and refines two individual solutions. The remaining
floating-point computations test asymptotics and possible counterexamples.
"""

from fractions import Fraction as Q
from functools import lru_cache
from math import comb, factorial, lcm

import mpmath as mp


DEGREE = 20
CENTERS = (
    ("4.56850187865003633497", "1.23467495174146780400", "3.48512540679297596210"),
    ("4.57458008092501126093", "1.23548271092364272152", "3.48838173867094280362"),
)


def moments(n):
    """Yield polynomials for [r^k]M as (coefficient, exponent tuple)."""
    t = [Q(1)]
    while len(t) <= n:
        i = len(t)
        t.append(-sum(t[j]*t[i-1-j] for j in range(i))/(2*i+1))
    assert all(abs(q)*2**i <= 1 for i, q in enumerate(t))
    for k in range(n+1):
        terms = [(Q(1, factorial(2*k+2)), (0, 0, 0))]
        for i in range(k+1):
            m = 2*(k-i)+1
            s = Q(1, factorial(m))
            v = s*(1-Q(1, 2**m))/2
            terms.append((t[i]*s, (1, 2*i+1, 0)))
            terms.append((t[i]*v, (1, 0, 2*i+1)))
            for j in range(k-i):
                m = 2*(k-i-j)
                w = (1-Q(1, 2**m))/(2*factorial(m))
                terms.append((t[i]*t[j]*w, (2, 2*i+1, 2*j+1)))
        yield terms


def uniform_certificate():
    """Bound all three equations and their derivatives on one parameter cube.

    The inequalities hold for any nodes in [0, 1/500], for either family
    of divided differences in the paper. All polynomial arithmetic is exact.
    """
    p = list(map(Q, ("4.56850187865", "1.23467495174", "3.48512540679")))
    L = [list(map(Q, row)) for row in (
        ("-2.081459", "-4.071199", "-0.731711"),
        ("-0.472731", "-0.577120", "-0.097290"),
        ("-1.397429", "-2.211905", "-0.392048"))]
    radii = list(map(Q, ("0.00001", "0.00025", "0.014")))
    N = 9
    # p_i + sum_j L_ij radii_j u_j, with |u_j| <= 1.
    aff = [[p[i]]+[L[i][j]*radii[j] for j in range(3)] for i in range(3)]
    D = lcm(*(v.denominator for row in aff for v in row))
    weights = [[int(D*v) for v in row] for row in aff]
    for i, row in enumerate(aff):
        width = sum(map(abs, row[1:]))
        assert row[0]-width>1 and row[0]+width<(5, 2, 4)[i]
        if not i:
            assert (row[0]+width)**2 < 21

    @lru_cache(None)
    def expand(a, b, c):
        # Return integer coefficients of (D h)^a (D x)^b (D y)^c.
        if not a+b+c:
            return {(0, 0, 0): 1}
        k = 0 if a else (1 if b else 2)
        parent = [a, b, c]
        parent[k] -= 1
        terms = {}
        for (i, j, h), val in expand(*parent).items():
            exps = ((i, j, h), (i+1, j, h), (i, j+1, h), (i, j, h+1))
            for e, w in zip(exps, weights[k]):
                terms[e] = terms.get(e, 0)+w*val
        return terms

    def variation(poly, denom):
        return Q(sum(abs(q)*sum(e) for e, q in poly.items()), denom)

    a, v, z = [0], [0], [0]
    for n, terms in enumerate(moments(N)):
        if n == 0:
            continue
        denom = lcm(*(q.denominator for q, _ in terms))*D**(2*n+2)
        poly = {}
        for q, e in terms:
            div = q.denominator*D**sum(e)
            assert denom % div == 0
            mult = q.numerator*(denom//div)
            for f, w in expand(*e).items():
                poly[f] = poly.get(f, 0)+mult*w
        a.append(Q(abs(poly[0, 0, 0]), denom))
        v.append(variation(poly, denom))
        if n <= 3:
            e = tuple(int(j == n) for j in (1, 2, 3))
            shift = denom*radii[n-1]
            assert shift.denominator == 1
            poly[e] -= int(shift)
            z.append(variation(poly, denom))

    expand.cache_clear()
    for i in (1, 2, 3):
        def w(n):
            return Q(comb(n, i), 500**(n-i))

        def major(n):
            return 80*8**n*w(n)

        # Both consecutive majorant ratios decrease with n.
        assert 2*(2*N+6)*major(N+2) < (2*N+4)*major(N+1)
        A = a[i]+sum(a[n]*w(n) for n in range(i+1, N+1))+2*major(N+1)
        V = z[i]+sum(v[n]*w(n) for n in range(i+1, N+1))+2*(2*N+4)*major(N+1)
        amax = (Q("0.005"), Q("0.14"), Q("0.82"))[i-1]
        vmax = (Q("0.23"), Q("0.51"), Q("0.11"))[i-1]
        assert A < radii[i-1]*amax and V < radii[i-1]*vmax
        assert amax+vmax < 1
        print("Uniform certificate", i, "residual and derivative ratios below",
              str(amax), str(vmax), flush=True)


def derivatives(terms, p):
    """Value and gradient, with no floating-point roundoff."""
    val = Q(0)
    grad = [Q(0)]*3
    for a, e in terms:
        monomial = a*p[0]**e[0]*p[1]**e[1]*p[2]**e[2]
        val += monomial
        for j in range(3):
            grad[j] += monomial*e[j]/p[j]
    return [val]+grad


def inverse(rows):
    t = [row+[Q(int(i == j)) for j in range(3)] for i, row in enumerate(rows)]
    for i in range(3):
        assert t[i][i]
        t[i] = [x/t[i][i] for x in t[i]]
        for j in range(3):
            if i != j:
                t[j] = [a-t[j][i]*b for a, b in zip(t[j], t[i])]
    return [row[3:] for row in t]


def refined_boxes():
    """Prove strict inequalities using integers and fractions."""
    N = DEGREE
    radius = Q(1, 10**11)
    def major(i, n):
        return Q(80*8**n*(2*n+2)**2*comb(n, i), 500**(n-i))
    tail = Q(1, 10**21)
    for i in (1, 2, 3):
        assert 2*major(i, N+1) < tail
        assert sum(major(i, n) for n in range(i, N+1)) + tail < 3_000_000
        assert major(i, N+2)/major(i, N+1) < Q(1, 2)  # ratios decrease
    c = list(moments(N))
    for k, rates in enumerate(((Q(0), Q(0)), (Q(1, 1000), Q(1, 500)))):
        p = list(map(Q, CENTERS[k]))
        assert all(z-radius>1 and z+radius<m for z, m in zip(p, (5, 2, 4)))
        assert (p[0]+radius)**2 < 21
        jets = [derivatives(terms, p) for terms in c]
        # Newton divided differences of orders 1 through 3.
        h = [Q(1)]+[Q(0)]*N
        rows = []
        for i, z in enumerate((rates[0], rates[0], rates[1], rates[1])):
            for n in range(1, N+1):
                h[n] += z*h[n-1]
            if i:
                rows.append([sum(h[n-i]*jets[n][k] for n in range(i, N+1))
                             for k in range(4)])
        residual = max(abs(row[0]) for row in rows)
        a = inverse([row[1:] for row in rows])
        bound = max(sum(map(abs, row)) for row in a)
        assert residual < Q(1, 10**15) and bound < 8
        assert bound*(9*3_000_000*radius+3*tail) < Q(1, 100)
        assert bound*(residual+tail) < radius/2
        print("Exact certificate", tuple(map(str, rates)),
              "residual < 1e-15, inverse norm < 8, contraction < 1/100", flush=True)


m = mp.mpf


def sinhc(t):
    return mp.sinh(t)/t if t else m(1)


class Tree:
    """Exact hyperbolic transfer for path densities p on [0,b], q on [b,1]."""

    def __init__(self, a, d, gamma, delta, p=1, q=1, b="0.5"):
        self.a, self.d, self.gamma, self.delta = map(m, (a, d, gamma, delta))
        p, q, b = map(m, (p, q, b))
        c = 1-b
        self.b, self.c, self.p, self.q = b, c, p, q
        self.scale = b*c*self.gamma*self.delta
        self.l, self.m = 1/(b*c*self.delta), 1/(b*self.gamma)
        self.alpha = (p*b*b+q*c*c)/6
        self.xf = ((self.l+self.m)/(2*self.alpha))**(m(1)/3)
        self.pf = 3*self.alpha*self.xf**2
        self.s1 = b*(p*b*b/6+q*c*c/2)+c*(p*b*b/2+q*c*c/6)
        self.b1 = p*b*b/2+q*c*c/6
        self.c2 = (p*p*b**4+q*q*c**4)/120+p*q*b*b*c*c/36
        self.J = self.l*self.a**3+self.m*self.d**3
        self.lambda_s = 3*self.a*self.d/self.J
        self.G0 = self.l*self.a+self.m*self.d
        self.chi = 6*self.a*self.d*self.G0-2*self.J

    def path(self, r):
        p, q, b, c = self.p, self.q, self.b, self.c
        x, y = b*mp.sqrt(p*r), c*mp.sqrt(q*r)
        cx, cy = mp.cosh(x), mp.cosh(y)
        sx, sy = sinhc(x), sinhc(y)
        P = p*b*b*sinhc(x/2)**2*cy/2 + q*c*c*sinhc(y/2)**2/2 + p*b*c*sx*sy
        return P/self.scale, b*sx*cy+c*sy*cx, cx*sy, sx*sy

    def mean(self, r, lam, R):
        # Compute physical arm responses in the original rate variable.
        z = mp.sqrt(r)
        f = self.gamma*R*(mp.tanh(self.a*lam*R*z)/z if z else self.a*lam*R)
        g = self.delta*R*(mp.tanh(self.d*lam*R*z)/z if z else self.d*lam*R)
        A, S, B, C = self.path(r)
        return A/R**2+(S*f+self.c*B*g+r*self.b*self.c*C*f*g)/(self.scale*R**2)

    def profile(self, v):
        u = mp.sqrt(v)
        a = mp.tanh(self.a*u)
        d = mp.tanh(self.d*u)
        return (a*d, self.l*a/u if u else self.l*self.a,
                self.m*d/u if u else self.m*self.d)

    def base(self, v, lam):
        t, g, h = self.profile(v)
        return t+lam*(g+h)

    def H(self, v):
        t, g, h = self.profile(v)
        return (1-t)/(g+h)

    def D(self, v):
        if not v:
            return self.lambda_s
        u = mp.sqrt(v)
        ta = mp.tanh(self.a*u)
        td = mp.tanh(self.d*u)
        a1, d1 = self.a*(1-ta*ta), self.d*(1-td*td)
        return v*(a1*td+d1*ta)/(self.l*(ta-u*a1)+self.m*(td-u*d1))

    def correction(self, v, lam):
        t, g, h = self.profile(v)
        return v*(self.alpha*t/lam**2+(self.s1*g+self.b1*h)/lam)


def newton2(fn, x, y):
    # The derivatives have fixed, explicit steps, independent of the working
    # precision required by the small physical value difference.
    delta = m("1e-12")
    for _ in range(12):
        a, b = fn(x, y)
        if max(abs(a), abs(b)) < m("1e-30"):
            return x, y
        c, e = fn(x+delta, y)
        d, f = fn(x, y+delta)
        c, e, d, f = (c-a)/delta, (e-b)/delta, (d-a)/delta, (f-b)/delta
        det = c*f-d*e
        x, y = x-(f*a-b*d)/det, y-(b*c-a*e)/det
    raise ArithmeticError("Newton iteration did not converge")


def birth(n, shape):
    with mp.workdps(76+2*n//3):
        R = m(10)**n
        eta = R**(-m(2)/3)
        T = mp.log(1/eta)
        params = shape(T)
        obj = Tree(*params)
        x, a, d = obj.xf, obj.a, obj.d
        k = 2*min(a, d)
        zeta = T*abs(a-d)/min(a, d)
        h = zeta/(1+mp.exp(zeta))
        nu = 1+mp.exp(-zeta)
        t0 = mp.log(nu*mp.e/(3*obj.alpha*x*x))
        l0 = 2*mp.log(T)+t0
        t1 = 2*l0-1+h*(2-l0)
        def equations(s, t):
            L = T+2*mp.log(T)+t
            lam = L*eta/(k*x)
            def F(y):
                rate = eta*(x*(1-y/L))**2
                return obj.mean(rate, lam, R)
            ds = m("1e-16")
            c = -L*L/(eta*x*x)
            fm, f0, fp = F(s-ds), F(s), F(s+ds)
            return c*(fp-fm)/(2*ds), c*(fp-2*f0+fm)/(ds*ds)
        s, t = newton2(equations, 1+(1-h)/T, t0+t1/T)
        assert max(abs(e) for e in equations(s, t)) < m("1e-25")
        err = t-t0-t1/T
        assert abs(err) < 30*(mp.log(T)/T)**2
        assert abs(s-1-(1-h)/T) < 30*mp.log(T)/T**2
        return s, t, t0, err


def test_birth():
    for key, shape in [("separate", lambda T:(5, 1, 2, 2)),
                       ("equal", lambda T:(1, 1, 2, 2)),
                       ("reversed", lambda T:(1, 8, 2, 2, 2, 3)),
                       ("near", lambda T:(1+2/T, 1, 2, 2))]:
        for n in (12, 60, 330):
            values = birth(n, shape)
            print("birth", key, n, *[mp.nstr(t, 10) for t in values], flush=True)


def peak(f):
    lo, hi = m("0.0001"), m(1)
    def slope(z):
        return mp.diff(f, z)
    assert slope(lo) > 0
    while slope(hi) > 0:
        hi *= 2
    return mp.findroot(slope, (lo, hi), solver="bisect", maxsteps=190, tol=m("1e-50"))


def test_death(border):
    obj = Tree(3, 1, 1, 54/m(11)) if border else Tree(5, 1, 1, 2, 2, 3)
    a, d, J, ls = obj.a, obj.d, obj.J, obj.lambda_s
    l, m0, s, t = obj.l, obj.m, obj.s1, obj.b1
    w = l*a*s+m0*d*t
    A1 = mp.re(mp.diff(lambda r: obj.path(r)[0], 0))
    if border:
        assert abs(6*(l*a**5+m0*d**5)-5*J*(a*a+d*d)) < m("1e-60")
        Z = a*d*(a*a-d*d)/630*(a*a-d*d)
        k = 2*(a*d*obj.alpha+ls*(l*a*d*d*s+m0*d*a*a*t)/3)/ls**2
        v0, vk, lk = 0, k/(6*Z), k*k/(4*Z*J)
    else:
        def E(v):
            lam = obj.D(v)
            num = mp.diff(lambda y: obj.correction(y, lam), v)
            den = -mp.diff(lambda y: sum(obj.profile(y)[1:]), v)
            return num/den
        v0 = peak(obj.D)
        vk, lk = -mp.diff(E, v0)/mp.diff(obj.D, v0, 2), E(v0)
    for R in map(m, (1000, 100000)):
        sig = 1/R**2
        sr = mp.findroot(lambda z: a*d-z*J/3+sig*w/z+sig*sig*A1/(z*z), ls)
        assert abs((sr-ls)*J*ls/(3*w*sig)-1) < 50*sig
        lam0 = sr if border else obj.D(v0)
        scale = sig*sig if border else sig
        def equations(x, t):
            lam = lam0+t*scale
            def val(v):
                return obj.mean(v/(lam*R)**2, lam, R)
            v = v0+x*sig
            return mp.diff(val, v)/scale, mp.diff(val, v, 2)/sig
        x, t0 = newton2(equations, vk, lk)
        error = max(abs(x/vk-1), abs(t0/lk-1))
        assert error < 250*sig
        print("death", "border" if border else "interior", mp.nstr(R, 2),
              *[mp.nstr(t, 12) for t in (x/vk, t0/lk)], flush=True)


def test_tie(obj, sign):
    if sign:
        assert sign*obj.chi > 0
    else:
        assert abs(obj.chi) < m("1e-60")
    x = obj.xf
    v0 = peak(obj.H) if sign < 0 else m(0)
    lam0 = obj.H(v0)
    g0 = sum(obj.profile(v0)[1:])
    j = obj.pf/g0
    f2 = obj.c2*x**4+(obj.l*obj.s1+obj.m*obj.b1)*x
    x1 = -(4*obj.c2*x**3+obj.l*obj.s1+obj.m*obj.b1)/(6*obj.alpha)
    v1, gain = m(0), m(0)
    if sign <= 0:
        k = mp.re(mp.diff(lambda v: obj.base(v, lam0), v0, 2))
        gp = mp.re(mp.diff(lambda v: sum(obj.profile(v)[1:]), v0))
        assert k > 0 and gp < 0
        v1, gain = -j*gp/k, j*j*gp*gp/(2*k)
    second = (f2+gain)/g0
    for R in map(m, (10**9, 10**15)):
        eta = R**(-m(2)/3)
        def equations(p, q, t):
            lam = lam0+j*eta+t*eta**2
            def slow(v):
                return obj.mean(v/(R*lam)**2, lam, R)
            def fast(y):
                return obj.mean(eta*y*y, lam, R)
            y, v = x+q*eta, v0+p*eta
            return (mp.diff(slow, v)/eta if sign <= 0 else p,
                    mp.diff(fast, y)/eta**2, (slow(v)-fast(y))/eta**2)
        p, q, t = mp.findroot(equations, (v1, x1, second), tol=m("1e-43"))
        assert max(abs(e) for e in equations(p, q, t)) < m("1e-36")
        deviations = [abs(q/x1-1), abs(t/second-1)]
        if sign <= 0:
            deviations.append(abs(p/v1-1))
        err = max(deviations)
        assert err < 1000*eta
        print("tie", sign, mp.nstr(R, 2), "max relative error",
              mp.nstr(err, 7), flush=True)


def test_crossover():
    eta = m("1e-8")
    R = eta**(-m(3)/2)
    for shift in (-10, -3, 3):
        o = Tree(2+mp.sqrt(3)+shift*eta, 1, 1, 2)
        ge, x = o.G0, o.xf
        k = mp.re(mp.diff(lambda v: o.base(v, 1/ge), 0, 2))
        diff = 2*o.J*o.pf-o.chi/eta
        v1 = max(0, diff)/(6*ge*k)
        assert (v1 > 0) == (shift != -10)
        f2 = o.c2*x**4+(o.l*o.s1+o.m*o.b1)*x
        second = (f2+v1*v1*k/2)/ge
        def equations(p, q, t):
            lam = (1+eta*o.pf)/ge+t*eta**2
            def slow(v):
                return o.mean(v/(R*lam)**2, lam, R)
            def fast(y):
                return o.mean(eta*y*y, lam, R)
            y, v = x+q*eta, p*eta
            return (mp.diff(slow, v)/eta if v1 else p,
                    mp.diff(fast, y)/eta**2, (slow(v)-fast(y))/eta**2)
        p, q, t = mp.findroot(equations, (v1, 0, second), tol=m("1e-43"))
        assert max(abs(e) for e in equations(p, q, t)) < m("1e-36")
        assert abs(t/second-1) < 1000*eta
        if v1:
            assert abs(p/v1-1) < 1000*eta
        else:
            lam = (1+eta*o.pf)/ge+t*eta**2
            assert mp.re(mp.diff(lambda r: o.mean(r, lam, R), 0)) > 0
        print("crossover", shift, "v/η and prediction",
              mp.nstr(p, 11), mp.nstr(v1, 11), flush=True)


def stress():
    """Search independently for a second interval of decreasing stationary λ.

    This diagnostic uses ordinary doubles and truncated path series. A finite
    grid may miss narrow reversals and gives no bound on their true number.
    """
    from math import exp, log, sinh, tanh
    from random import Random
    rng = Random(2734)
    n = 24

    def conv(a, b):
        t = [0.]*(n+1)
        for i, x in enumerate(a):
            for j in range(n+1-i):
                t[i+j] += x*b[j]
        return t

    def add(a, b):
        return [x+y for x, y in zip(a, b)]

    def part(length, p):
        z = length**2*p
        C = [z**k/factorial(2*k) for k in range(n+1)]
        S = [length*z**k/factorial(2*k+1) for k in range(n+1)]
        return C, S, [0.]+[p*s for s in S[:-1]], C

    def join(left, right):
        A, B, C, D = left
        E, F, G, H = right
        return (add(conv(E, A), conv(F, C)), add(conv(E, B), conv(F, D)),
                add(conv(G, A), conv(H, C)), add(conv(G, B), conv(H, D)))

    def path(length):
        h = rng.uniform(0.04, .96)*length
        return join(part(h, rng.uniform(1, 4)), part(length-h, rng.uniform(1, 4)))

    def weights(series, k):
        return [v*(i+k) for i, v in enumerate(series)][::-1]

    def value(series, r):
        y = 0.
        for v in series:
            y = y*r+v
        return y

    def shape(t):
        z = 2*t
        if z < .01:
            e = z*z*(-1/6+z*z*(7/360-31*z*z/15120))
            return tanh(t), e/2, 1+e
        e = z/sinh(z) if z < 700 else 0.
        return tanh(t), (e-1)/2, e

    counts = {}
    for case in range(96):
        b = rng.uniform(.01, .99)
        left, right = path(b), path(1-b)
        C, S, _, _ = join(left, right)
        P = weights(C[1:], 0)
        V = conv(left[0], right[1])
        W = conv(left[1], right[1])
        a, d = 1., 10**rng.uniform(0, 2)
        if case % 2:
            a, d = d, a
        H = 10**rng.uniform(-1, 4)
        J = 10**rng.uniform(-1, 4)
        graph = []
        for i in range(81):
            u = 10**(-5+7*i/80)
            t1, e1, b1 = shape(a*u)
            t2, e2, b2 = shape(d*u)
            v1 = weights(S, e1)
            v2 = weights(V, e2)
            v3 = weights(W, (b1+b2)/2)
            h, j = H*t1, J*t2

            def derivative(logz):
                z = exp(logz)
                r = z*z
                return (z*value(P, r)+h*value(v1, r)+j*value(v2, r)
                        +z*h*j*value(v3, r))

            lo, hi = -80., log(8)/2
            assert derivative(lo)<0 and derivative(hi)>0
            for _ in range(45):
                mid = (lo+hi)/2
                if derivative(mid) < 0:
                    lo = mid
                else:
                    hi = mid
            graph.append(log(u)-(lo+hi)/2)
        signs = []
        for x, y in zip(graph, graph[1:]):
            if abs(x-y) > 1.e-8:
                s = "+" if y>x else "-"
                if not signs or signs[-1] != s:
                    signs.append(s)
        pattern = "".join(signs)
        counts[pattern] = counts.get(pattern, 0)+1
        assert pattern in ("+", "-+", "+-+"), (case, graph)
    print("stationary graph sign patterns", counts, flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use Python with assertions enabled.")
    uniform_certificate()
    refined_boxes()
    stress()
    test_birth()
    with mp.workdps(76):
        test_death(True)
        test_death(False)
        test_tie(Tree(5, 1, 1, 2, 2, 3), -1)
        test_tie(Tree(2+mp.sqrt(3), 1, 1, 2), 0)
        test_tie(Tree(2, 1, 1, 2), 1)
        test_tie(Tree(1, 8, 1, 1, 4, 1, "0.33"), -1)
        test_crossover()
