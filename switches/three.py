"""Check the three-state test by first-step conditioning with exact fractions.

Research by AI utilising a research process developed by Alistair David Bates Price.
Run with Python and SymPy. Inputs and equations are in switches.tex.
"""
import sympy as s


def check():
    r, cost = s.symbols("r cost", nonnegative=True)
    q = s.Matrix([[-2, 1, 0], [1, -2, 1], [0, 1, -1]])
    p = s.Matrix([[7, 8, 18]]) / 33
    ones = s.ones(3, 1)
    assert q * ones == s.Matrix([-1, 0, 0])
    assert p * ones == s.ones(1, 1)
    # Elapsed means come from a unit running cost, plus the charge
    # at rate r. A reward of one per clock event gives the reset count.
    system = r * s.eye(3) - q - r * ones * p
    det = s.Poly(system.det(), r)
    assert all(x > 0 for x in det.all_coeffs())
    solve = system.inv()
    mean = (p * solve * ones * (1 + cost * r))[0].cancel()
    resets = (p * solve * ones * r)[0].cancel()
    assert s.cancel(s.diff(mean, cost) - resets) == 0
    switch = s.Rational(1, 264)
    value = s.Rational(169, 33)
    gap = s.factor(mean.subs(cost, switch) - value)
    assert s.cancel(gap - r * (r - 9) ** 2 / (8 * (7 * r ** 2 + 29 * r + 33))) == 0
    assert resets.subs(r, 0) == 0
    assert resets.subs(r, 9) == s.Rational(312, 7)
    print("Exact three-state gap", gap)
    print("Expected resets at the two optima", resets.subs(r, 0), resets.subs(r, 9))


if __name__ == "__main__":
    check()
