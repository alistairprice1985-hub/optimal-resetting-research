"""Construct exact reset distributions using a fixed rational transient generator.

Examples and interpretation in design.md. Requires SymPy.
"""
import argparse
import json
import random
from math import prod
import sympy as s

r = s.Symbol("r")


def poly(f):
    return s.Poly(f, r, domain=s.QQ)


def check(ok, message):
    if not ok:
        raise ArithmeticError(message)


def validate(Q):
    n = Q.rows
    if not n or Q.cols != n or any(x.is_Rational is not True for x in Q):
        raise ValueError("Expected a nonempty square rational matrix")
    if any(Q[i, j] < 0 for i in range(n) for j in range(n) if i != j):
        raise ValueError("Off-diagonal rates must be nonnegative")
    kill = -Q*s.ones(n, 1)
    if min(kill) < 0 or max(kill) <= 0:
        raise ValueError("Row sums must be nonpositive, with at least one negative")
    for A in (Q, Q.T):
        seen = {0}
        for _ in range(n):
            seen |= {j for i in seen for j in range(n) if A[i, j] > 0}
        if len(seen) < n:
            raise ValueError("The transient block must be irreducible")


def common_denominator(Q):
    """First exact Krylov dependence. D annihilates the restricted operator."""
    K = s.ones(Q.rows, 1)
    while True:
        col = Q*K[:, -1]
        more = K.row_join(col)
        if more.rank() > K.cols:
            K = more
            continue
        coeff = K.gauss_jordan_solve(col)[0]
        D = poly(r**K.cols-sum(a*r**i for i, a in enumerate(coeff)))
        check(poly(Q.charpoly(r).as_expr()).rem(D).is_zero, "denominator")
        return D


def resolvent(Q, x):
    return (x*s.eye(Q.rows)-Q).inv()


def choose(Q, D, bits):
    """Try progressively closer rational approximations to the Perron rate."""
    n, S = Q.rows, D.degree()
    J = s.ones(n, 1)
    L = s.Matrix.vstack(*[D.eval(i)*(resolvent(Q, i)*J).T for i in range(S)])
    right = L.T*(L*L.T).inv()
    check(L*right == s.eye(S), "right inverse")
    for precision in range(bits, bits+513, 8):
        delta = s.Rational(1, 2**precision)
        (left, upper), order = D.intervals(eps=delta)[-1]
        check(order == 1 and upper <= 0, "Perron root")
        beta = -left+delta if S % 2 else -upper-delta
        if beta <= 0 or (-1)**S*D.eval(-beta) <= 0:
            continue
        epsilon = abs(D.eval(-beta))
        if (Q+beta*s.eye(n)).det() == 0:
            continue
        base = resolvent(Q, -beta).T*J
        if sum(base) == 0:
            continue
        base /= sum(base)
        if min(base) <= 0:
            continue
        controls = []
        for j in range(S):
            P = poly((-1)**(S-1)*(-r/beta)**j)
            B = (D+P*epsilon).exquo(poly(r+beta))
            target = s.Matrix([B.eval(i) for i in range(S)])
            law = base+right*(target-L*base)
            check(sum(law) == 1 and L*law == target, "invalid interpolation")
            if min(law) <= 0:
                break
            controls.append(law)
        if len(controls) == S:
            return beta, epsilon, s.Matrix.hstack(*controls), (-upper, -left)
    raise ArithmeticError("Could not certify positivity in the precision budget. Increase --bits.")


def certify(Q, law, beta, epsilon, D, P, knots):
    """Check both the survival identity and mean via the full reset generator."""
    B = (D+P*epsilon).exquo(poly(r+beta))
    n = Q.rows
    J, I = s.ones(n, 1), s.eye(n)
    check(min(law) > 0 and sum(law) == 1, "invalid final law")
    check(B.LC() == 1 and B.degree() == D.degree()-1, "degree or normalization")
    check((poly(r+beta)*B-D) == P*epsilon, "contact polynomial")
    # Each crossed identity in x below has degree at most n+S-1.
    # The sample count exceeds that degree, so these are polynomial checks.
    grid = set(range(n+D.degree()+1)) | set(knots)
    for x in grid:
        d, b = D.eval(x), B.eval(x)
        survival = (law.T*resolvent(Q, x)*J)[0]
        check(survival*d == b, "survival mismatch")
        Z = -Q+x*(I-J*law.T)
        M = (law.T*Z.inv()*J)[0]
        check(d-x*b > 0 and M*(d-x*b) == b, "reset mismatch")
        check((beta*M-1)*(d-x*b) == epsilon*P.eval(x), "mean gap")
        if x in knots:
            check(beta*M == 1, "prescribed target")
    return B


def design(Q, knots, bits=12):
    """Q is a rational SymPy matrix. Knots are nonnegative rationals."""
    validate(Q)
    D = common_denominator(Q)
    degree = D.degree()-1
    if len(knots) > degree:
        raise ValueError(f"At most {degree} knots counting multiplicity")
    if any(s.sympify(x).is_Rational is not True or x < 0 for x in knots):
        raise ValueError("Use nonnegative rational knots")
    beta, epsilon, controls, bracket = choose(Q, D, bits)
    # Expand the convex combination in x = -r/beta.
    c = poly(prod((x+beta*r)/(x+beta) for x in knots))
    weights = s.Matrix([c.nth(i) for i in range(degree+1)])
    check(sum(weights) == 1 and min(weights) >= 0, "invalid barycentric coordinates")
    law = controls*weights
    P = poly((-1)**degree*prod((x-r)/(x+beta) for x in knots))
    check(P.eval(-beta) == (-1)**degree, "normalization at -beta")
    B = certify(Q, law, beta, epsilon, D, P, knots)
    return dict(N=Q.rows, S=D.degree(), D=str(D.as_expr()), beta=str(beta),
                alpha_bracket=list(map(str, bracket)), epsilon=str(epsilon),
                mean_target=str(1/beta), knots=list(map(str, knots)),
                normalized_P=str(P.as_expr()), B=str(B.as_expr()),
                law=list(map(str, law)), min_control_entry=str(min(controls)),
                controls=[list(map(str, controls[:, i])) for i in range(controls.cols)])


def cases():
    rng = random.Random(1909)
    for n in range(2, 7):
        A = s.Matrix(n, n, lambda i,j: rng.randint(1, 5) if i != j else 0)
        kill = s.diag(*(rng.randint(1, 7) for _ in range(n)))
        yield "asymmetric", A-s.diag(*list(A*s.ones(n,1)))-kill
        A += A.T
        mass = s.diag(*(rng.randint(1, 4) for _ in range(n)))
        Q = mass.inv()*(A-s.diag(*list(A*s.ones(n,1))))-kill
        check(mass*Q == Q.T*mass, "detailed balance")
        yield "reversible", Q
        path = s.zeros(n)
        for i in range(n-1):
            path[i, i+1] = rng.randint(1, 3)
            path[i+1, i] = rng.randint(1, 3)
        path -= s.diag(*list(path*s.ones(n, 1)))
        path[-1, -1] -= 2
        yield "one-endpoint", path
    yield "uniform-kill", s.ones(4)-6*s.eye(4)
    yield "hidden-repeat", s.ones(5)-6*s.eye(5)-s.diag(1,0,0,0,0)
    H = s.diag(1, 1, s.Rational(5,4))
    defective = s.ones(3)-6*s.eye(3)+s.Matrix([1,-1,0])*s.Matrix([[1,1,-2]])/8
    yield "Jordan-block", H.inv()*defective*H
    cycle = s.Matrix([[-5,4,0],[0,-5,4],[4,0,-5]])
    yield "complex-pair", H.inv()*cycle*H


def test():
    count = 0
    for name, Q in cases():
        D = common_denominator(Q)
        d = D.degree()-1
        if name == "Jordan-block":
            check(D == poly((r+3)*(r+6)**2), "Jordan mode not retained")
        if name == "complex-pair":
            check(D.count_roots(-s.oo, s.oo) < D.degree(), "missing complex modes")
        if name == "hidden-repeat":
            check(D.degree() == 2, "hidden dimension")
        if name == "one-endpoint":
            check(D.degree() == Q.rows, "path observability")
        knots = [s.Rational(j+1,3) for j in range(d)]
        answer = design(Q, knots)
        # Check every vertex control directly against the reset generator.
        b, e = s.Rational(answer["beta"]), s.Rational(answer["epsilon"])
        for j, column in enumerate(answer["controls"]):
            law = s.Matrix([s.Rational(x) for x in column])
            certify(Q, law, b, e, D, poly((-1)**d*(-r/b)**j), [0]*j)
            count += 1
        # Double interior roots plus zero when d is odd give multiple global minima.
        minima = [s.Rational(1+2*(j//2), 2) for j in range(2*(d//2))]
        if d % 2:
            minima.append(0)
        other = design(Q, minima)
        check(other["controls"] == answer["controls"], "knot-dependent controls")
        count += 2
        print(f'{name:15} N={Q.rows} S={d+1} beta={b} minima={minima}')
    print(f"Verified {count} laws across 19 generators")


def parse(x):
    if not isinstance(x, (str, int)) or isinstance(x, bool):
        raise ValueError("Use integers or quoted fractions")
    return s.Rational(x)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--matrix", help="JSON array of arrays with integers or quoted fractions")
    parser.add_argument("--knots", nargs="*", default=[], help="nonnegative fractions, repeated as needed")
    parser.add_argument("--bits", type=int, default=12, help="starting root-isolation precision")
    args = parser.parse_args()
    if args.matrix:
        raw = json.loads(args.matrix)
        A = s.Matrix([[parse(x) for x in row] for row in raw])
        print(json.dumps(design(A, [parse(x) for x in args.knots], args.bits), indent=2))
    else:
        if args.knots:
            parser.error("--knots requires --matrix")
        test()
