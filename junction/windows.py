"""Two improvement intervals on a unit Y. All checks use integers or fractions.
Run as python3 junction/windows.py. The plot is unnecessary for the checks.
"""
from collections import defaultdict
from fractions import Fraction as Q
from math import factorial
from resolution import Box

# Layer (length times 100, square root of density), from attachment to leaf
BANDS = [(2, 1), (7, 16), (86, 1), (5, 16)]
BASE = Q(1, 2) + Q(3, 200) * sum(n*p*p for n, p in BANDS)
TESTS = [(Q(3,10), -4700), (Q(1), 3198), (Q(12,5), -4025)]


def require(b):
    if not b:
        raise ArithmeticError("failed exact check")


def series(x, j):
    """cosh for j=0, sinh for j=1."""
    require(0 <= x <= 4)
    s = sum(x**(2*i+j)/factorial(2*i+j) for i in range(16))
    return Box(s, s+Q(2*4**(32+j), factorial(32+j)))


def relative(z):
    a, b = Box(1), Box(0)
    for n, p in reversed(BANDS):
        x = n*p*z/100
        c, s = series(x, 0), series(x, 1)
        a, b = p*c*a+s*b, p*p*s*a+p*c*b
    v = b/a
    return ((series(z, 0)-1)*(1+v*v/2)+3*series(z, 1)*v/2)/(z*z*BASE)-1


# Laurent polynomial arithmetic, keyed by exponent
def lin(*terms):
    z = defaultdict(int)
    for wt, u in terms:
        for i, b in u.items():
            z[i] += wt*b
    return {i:j for i, j in z.items() if j}


def mul(x, y):
    z = defaultdict(int)
    for a, b in x.items():
        for c, d in y.items():
            z[a+c] += b*d
    return {i:j for i, j in z.items() if j}


def diff(x):
    return {a:a*b for a, b in x.items() if a}


def polynomials():
    a, b = {0:1}, {}
    for n, p in reversed(BANDS):
        i = n*p
        plus, minus = {i:1, -i:1}, {i:1, -i:-1}
        a, b = (lin((p, mul(plus,a)), (1, mul(minus,b))),
                lin((p*p, mul(minus,a)), (p, mul(plus,b))))
    d = mul(a, a)
    c = lin((1, mul({100:1, -100:1, 0:-2}, lin((2,d), (1,mul(b,b))))),
            (3, mul({100:1, -100:-1}, mul(a,b))))
    f = lin((1, mul(diff(c),d)), (-1, mul(c,diff(d))))
    g = mul(c, d)
    return f, g


def locate():
    """Bracket crossings and turns using only the values of the mean."""
    step = Q(1, 1000000)
    for i, k in enumerate([651413, 1488416, 2912810]):
        x, y = k*step, (k+1)*step
        s = (-1)**i
        require((s*relative(x)).hi < 0 < (s*relative(y)).lo)
        print("Crossing in sqrt(rate) at", k, "to", k+1, "millionths")
    for i, (k, val) in enumerate([(326659, -4761), (1004372, 3198), (2235419, -4271)]):
        x, z, y = (k-2)*step, k*step, (k+2)*step
        a, b, c = relative(x), relative(z), relative(y)
        s = (-1)**i
        require((s*b).hi < min((s*a).lo, (s*c).lo))
        # r M(r) is increasing. The extremum is in (x^2,y^2).
        low, high = (1+a.lo)*(x/y)**2-1, (1+c.hi)*(y/x)**2-1
        require(val-4 < low*100000 <= high*100000 < val+4)
        print("Turn in sqrt(rate) at", k-2, "to", k+2,
              "millionths, relative change in 1e-5 units:", val-4, val+4)


def signs():
    f, g = polynomials()
    top = max(f)
    require(top == max(g) == 1220 and f[top] == 100*g[top] > 0)
    require(all(f.get(-i) == -v for i, v in f.items()))
    require(all(g.get(-i) == v for i, v in g.items()))
    require(sum(g.values()) == 0)
    n = 400
    rows = [(i, f.get(i,0), g.get(i,0)) for i in sorted(set(f)|set(g)) if i > 0]
    for j in range(2, n, 2):
        q = sum((j*u-2*i*v)*i**(j-1) for i, u, v in rows)
        want = 0 if j == 2 else (-1 if j < 10 or 16 <= j < 32 else 1)
        require((q > 0)-(q < 0) == want)
    lead = (n*f[top]-2*top*g[top])*top**(n-1)
    tail = sum((n*abs(u)+2*i*abs(v))*i**(n-1) for i, u, v in rows if i < top)
    require(10*lead > 13*tail > 0)
    print("M' numerator in even powers, starting at 4: - through 8, + through 14, - through 30, + thereafter")
    print("Dominant term exceeds 1.30 times the residual bound at degree 400")


if __name__ == "__main__":
    require(sum(n for n, p in BANDS) == 100 and BASE == Q(479,10))
    print("M(0) =", BASE)
    for z, t in TESTS:
        v = 100000*relative(z)
        require(t < v.lo <= v.hi < t+1)
        print(z*z, "lower and upper bounds in units of 1e-5:", t, t+1)
    signs()
    locate()
