"""Exact finite checks for the fixed-rate serial chain in Section 4 of physics.tex."""
import sympy as sp

r, t = sp.symbols("r t")


def verify(n):
    epsilon = sp.Rational(1, 16 ** (n + 1))
    a = 1 + (-1) ** n * epsilon
    denominator = (r + a) * (r + 2) ** (n + 1)
    numerator = sp.cancel(
        (denominator - epsilon * r**2 * (r**n - t * (1 + r))) / (1 + r)
    )
    assert numerator.is_polynomial(r, t)
    residual = numerator
    weights = []
    for k in range(1, n + 2):
        weight = residual.expand().coeff(r, n + 2 - k) / 2**k
        weights.append(weight)
        basis = 2**k * (r + 2) ** (n + 1 - k) * (r + a)
        residual = (residual - weight * basis).expand()
    weights.append(residual / (2 ** (n + 1) * a))
    rebuilt = sum(
        weights[k-1] * 2**k * (r+2)**(n+1-k) * (r+a)
        for k in range(1,n+2)
    ) + weights[-1] * a * 2**(n+1)
    assert (rebuilt - numerator).expand() == 0
    assert (sum(weights) - 1).expand() == 0
    assert all(not w.has(r) and sp.degree(w, t) <= 1 for w in weights)
    least = min(w.subs(t, sign) for w in weights for sign in (-1, 1))
    assert least > 0
    print(f"N={n+2:2d}, minimum endpoint weight approximately {float(least):.8g}")


if __name__ == "__main__":
    for order in range(1, 12):
        verify(order)
