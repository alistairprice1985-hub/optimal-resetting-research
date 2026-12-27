"""Exact finite tests of the residue kernel in extensions/asymmetric.tex.

Use Gaussian rationals, including at the complex anchor. Compute permanents
by a subset recurrence and Laurent coefficients independently by power
series division. No limiting argument is needed in the repeated-node tests.
"""
from functools import lru_cache
from math import prod
from sympy import QQ_I as G

ZERO, ONE = G(0), G(1)


def norm(x):
    return x.x*x.x + x.y*x.y


def minors(cols, roots):
    k = len(cols)
    assert len(roots) < k

    @lru_cache(None)
    def permanent(mask):
        n = mask.bit_count()
        if not n:
            return ONE
        total = ZERO
        for i, x in enumerate(cols):
            if mask & (1 << i):
                p = permanent(mask ^ (1 << i))
                if n <= len(roots):
                    p /= x + roots[n-1]
                total += p
        return total

    return [permanent(((1 << k) - 1) ^ (1 << i)) for i in range(k)]


def mul(a, b):
    result = [ZERO]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            result[i+j] += x*y
    return result


def factors(values):
    result = [ONE]
    for x in values:
        result = mul(result, [-x, ONE])
    return result


def shifted(poly, x):
    out = [poly[-1]]
    for a in reversed(poly[:-1]):
        out = mul(out, [x, ONE])
        out[0] += a
    return out


def residue(poly, nodes, weights, x):
    # Sum over terms in K, avoiding simplification of the rational function.
    numerator = shifted(poly, x)
    total = ZERO
    for y, v in zip(nodes, weights):
        den = shifted(factors(nodes + [y]), x)
        order = next(j for j, c in enumerate(den) if c)
        if order == 0:
            continue
        den = den[order:]
        quot = []
        for i in range(order):
            rhs = numerator[i] if i < len(numerator) else ZERO
            rhs -= sum((den[j]*quot[i-j] for j in range(1, min(i+1,len(den)))), ZERO)
            quot.append(rhs/den[0])
        total += v*quot[-1]
    return total


def check(xs, roots, w):
    k = len(xs)
    assert w not in xs and G(1).x/16 <= norm(w) <= 1 and w.x >= 0
    raw = minors(xs, roots)
    scale = sum(raw, ZERO)
    omega = [a/scale for a in raw]
    assert sum(omega, ZERO) == ONE and all(a.x > 0 and a.y == 0 for a in omega)
    gamma = [a/scale for a in minors(xs+[w], roots)]
    assert gamma[-1] == ONE
    assert all(norm(a) <= 36*k*k*norm(b) for a,b in zip(gamma,omega))
    # Choose f' = D. Thus every specified root has exactly its listed order.
    f = [G(13)] + [a/G(i+1) for i,a in enumerate(factors(xs))]
    p = factors([-x for x in roots])  # common normalization unnecessary
    fp = mul(f,p)
    for x in set(xs):
        for poly in (p, fp):
            assert residue(poly, xs, omega, x) == ZERO
            assert residue(poly, xs+[w], gamma, x) == ZERO
    assert residue(p, xs+[w], gamma, w) == ZERO
    assert residue(fp, xs+[w], gamma, w) == prod((w+b for b in roots), start=ONE)
    for nu in (G(1)/G(99), G(1), G(11)):
        base = sum((v/(-nu-x) for x,v in zip(xs,omega)),ZERO)
        test = sum((v/(-nu-x) for x,v in zip(xs+[w],gamma)),ZERO)/(-nu-w)
        assert base.x < 0 and base.y == 0
        assert norm(test) <= (72*k)**2*norm(base)


if __name__ == "__main__":
    cases = 0
    for k in range(1,8):
        for d in sorted({0, k//2, k-1}):
            for repeated in range(3):
                xs = [G(i+1 if not repeated else 1+i%repeated)/G(k) for i in range(k)]
                roots = [G(i+1 if not repeated else 2)/G(5) for i in range(d)]
                check(xs, roots, [G(0,1)/G(4), G(2,1)/G(3), G(3)/G(7)][repeated])
                cases += 1
    print(cases, "exact kernel checks, including confluent nodes and complex anchors")
