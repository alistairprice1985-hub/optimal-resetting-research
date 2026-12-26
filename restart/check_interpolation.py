"""Exact fixed-generator audit. Python 3.10+, no dependencies. Run without -O."""
from math import comb
from random import Random

if not __debug__:
    raise RuntimeError("Run without -O so all checks are active.")


def realize(d, x):
    # x_i = L*(-1)^(d+i) p_i, L=sum x_i clears rational denominators.
    L = sum(x)
    assert len(x) == d + 1 and L > 0 and sum(map(abs, x)) <= 3 * L
    E = 16 ** max(2, d)
    b = E + (-1) ** (d + 1)   # a=b/E
    u = b - 2 * E             # E(r+a) = E*y + u for y=r+2.
    p = [v * (-1) ** (d+i) for i, v in enumerate(x)]
    # Construct L*P(y-2) in ascending powers by binomial translation.
    shifted = [0] * (d + 1)
    for i, c in enumerate(p):
        if c:
            for j in range(i + 1):
                shifted[j] += c * comb(i, j) * (-2) ** (i-j)
    # B = L*E*D - L*r*P, divided by 1+r = y-1.
    B = [0] * (d + 2)
    B[d], B[d+1] = L*u, L*E
    for i, c in enumerate(shifted):
        B[i] += 2*c
        B[i+1] -= c
    for i in range(d+1, 0, -1):
        B[i-1] += B[i]
    assert B[0] == 0
    # L*E*A is B[1:]. Synthetic division by E*y+u isolates serial weights.
    scale = E**d * b
    denominator = scale * 2**d
    weights = []
    carry = 0
    for k in range(1, d+1):
        carry, rem = divmod(scale * B[d+2-k] - u*carry, E)
        assert rem == 0
        weights.append(carry * 2**(d-k))
    last, rem = divmod(scale * B[1] - u*carry, b)
    assert rem == 0
    weights.append(last)
    assert sum(weights) == L * denominator and min(weights) > 0
    # Rebuild the law of one attempt in the original r-coordinate.
    # Horner reconstruction of sum_k w_k 2^k (r+2)^(d-k).
    poly = []
    for k, w in enumerate(weights[:-1], 1):
        poly = [(u << 1) + v for u,v in zip(poly+[0],[0]+poly)]
        poly[0] += w << k
    coeff = [b*u + E*v for u,v in zip(poly+[0],[0]+poly)] + [0]
    coeff[0] += weights[-1] * b * 2**d
    for i in range(d+2):
        # independent coefficient identity (1+r) A + epsilon*r*P = D
        lhs = coeff[i] + (coeff[i-1] + denominator*p[i-1] if i else 0)
        rhs = (b*comb(d,i)*2**(d-i) if i<=d else 0)
        if i:
            rhs += E*comb(d,i-1)*2**(d-i+1)
        assert lhs == L*denominator*rhs
    return weights


def audit(d):
    units = [[int(i == j) for i in range(d+1)] for j in range(d+1)]
    law = [realize(d, x) for x in units]
    # The entire signed coefficient polytope is 2*simplex - simplex.
    # Optimize each affine weight separately over this exact set.
    for row in zip(*law):
        assert 2*min(row) - max(row) > 0
    rng = Random(d)
    controls = []
    for _ in range(3):
        u = [rng.randrange(1, 10**12) for i in range(d+1)]
        v = [rng.randrange(1, 10**12) for i in range(d+1)]
        controls.append([2*c*sum(v)-e*sum(u) for c,e in zip(u,v)])
    # Endpoints and interior of a line with boundary norm 3.
    controls.extend([[2*i-j for i,j in zip(units[0], units[-1])],
                     [2*j-i for i,j in zip(units[0], units[-1])],
                     [i+j for i,j in zip(units[0], units[-1])]])
    # P from exact rational knots, including a repeated zero and extreme scales.
    for roots in [[(0,1),(0,1),(10**100,1),(1,10**100),(4,3)],
                  [(10**30,1)], [(1,10**30)], [(1,1)]]:
        x = [1]
        for i in range(d):
            h, k = roots[i % len(roots)]
            x = [h*v+k*w for v,w in zip(x+[0],[0]+x)]
        controls.append(x)
    for x in controls:
        assert realize(d,x) == [sum(v*w for v,w in zip(x,row)) for row in zip(*law)]
    return len(law) + len(controls)


if __name__ == "__main__":
    degrees = [*range(1,33),40,48,64,80,96,128]
    cases = sum(audit(d) for d in degrees)
    print(f"PASS: {cases} exact polynomial identities across {len(degrees)} orders.")
    print("All affine weights strictly positive on the entire specified polytope at each order.")
