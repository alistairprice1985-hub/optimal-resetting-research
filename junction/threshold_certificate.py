"""Exact rational witness for failure of a stronger universal uniqueness threshold.

See threshold-research.md. The assertions prove existence of coexistence along
a continuous path of unit-background strings with two high-density bands.
No floating-point evaluation enters the certificate.
"""
from fractions import Fraction as F


def check(scale: int, s: F) -> None:
    K = scale**16
    L = s / scale**8
    assert F(2, 9) < K * L**2 < F(2, 9) + F(1, 10**12)
    assert L < 1
    b = c = F(1, 2)
    # Unit background plus K - 1 on the last three quarters of the short arm.
    a = L / 4
    m = a + K * (L - a)
    p = ((m**3 - (m - a) ** 3) + K**2 * (L - a) ** 3) / (3 * m)
    S1, S2, W1 = F(1, 6), F(1, 120), F(1, 12)
    assert W1 < p < S1
    A1 = F(1, 24) + m * (S1 - p)
    A2_upper = F(1, 720) + m * (S2 + m * L * p)
    # Unit-length long arm with movable band [y, y+t].
    t = F(1, scale**7)
    mass = (K - 1) * t
    n = 1 + mass
    y_max = m / n
    assert y_max + t < 1
    q_initial_upper = n * t + 1 / n
    assert q_initial_upper < b * m * W1 / p
    q_at_stationarity = S1 + b * m + A1 / (c * n)
    assert mass**2 * y_max / n > q_at_stationarity
    variance_upper = (mass * t + 1) ** 2 + (mass * (y_max + t) + 1) ** 2 / n
    second_upper = A2_upper + q_at_stationarity * A1 + c * n * (
        S2 + b * m * (W1 - p) + variance_upper
    )
    assert second_upper < 0
    print("Certified by rational inequalities.")
    print("K =", K)
    print("KL^2 - 2/9 =", K * L**2 - F(2, 9))


if __name__ == "__main__":
    check(10**14, F(471404520792, 10**12))
