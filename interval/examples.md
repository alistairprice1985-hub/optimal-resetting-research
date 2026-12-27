# Prescribing rates on the Brownian interval

The process has generator $d^2/dy^2$ on $[0,1]$, reflection at zero and absorption at one. Every attempt samples the same atomic distribution. Use Python 3 with mpmath (tested with 1.3.0) in this directory.

```sh
python3 examples.py
python3 examples.py global 10 1000 --probe 100
python3 examples.py global 0 10 500 --probe 3 100
python3 examples.py global 5 100 2500
python3 examples.py stationary 2 100 10000
python3 examples.py stationary 0 100
```

The first command reproduces the four paper examples, with [recorded output](examples-results.txt). Input rates may be nonnegative integers, decimal strings or rational fractions. For example, use `1/2`. The implementation accepts distinct prescribed rates. It does not handle repeated stationary knots. A zero in a global list means zero itself must minimize. A zero in a stationary list means the right derivative must vanish. These conditions differ.

**Illustrative result.** For two global minima at rates 10 and 1000, the common mean is approximately 0.319007. The mean at 100 is approximately 0.489554. In a separate construction with stationary rates 2, 100 and 10000, the minima at the first and last have different means, approximately 0.390618 and 0.072699. See [the table and verification](numbers.tex).

## Search

For $k$ positive global rates take $k$ interior locations and include a reflector atom if zero is requested. For $j$ stationary rates divide $j+1=2k+z$ with $z$ either zero or one. Use $k$ interior locations and $z$ reflector atoms.

Start with all rates coalesced at zero. Write $c_i=\mathbb E y^{2i}$. The confluent moment equations yield
$$c_i=(2i)!\sum_{h=0}^i(-m)^h/(2i-2h)!.$$
Find a numerical zero near $4/\pi^2$ of the determinant with entries $c_{i+j+z}$, indexed from 0 through $k$. The kernel polynomial supplies the squared interior nodes. Solve the corresponding moment system for probabilities. Continuation scales every requested rate by the same number, gradually raising it to one. Each step uses Newton iteration with an analytic Jacobian and adaptive step size. Failure of this numerical search says nothing about nonexistence. For difficult, closely spaced or numerous knots, try increasing `--digits` from 100 or adjusting `--radius-bits`. The existence theorem gives no guarantee for this specific Newton path.

In global mode the equations are normalization, $H_m=H_m'=0$ at each positive rate and, when requested, $1-2m-\sum w_i y_i^2=0$. In stationary mode put $C=\sum w_i K_s(y_i)$ and $L_s=K_s(1)$. Use normalization and
$$s(L_s'C-L_s C')-L_s C+C^2=0$$
at every positive rate. For a stationary point at zero use $1-\sum w_i y_i^4-12b+24b^2=0$ with $b=\sum w_i y_i^2/2$. These are $s^2 C^2 M'$ and $24M'(0)$ on the mass-one hyperplane.

## Certificate

A numerical approximation alone does not certify a law. After choosing a candidate and approximate inverse, the check uses integer arithmetic and rational conversion. The output gives dyadic center numerators over $2^{420}$ in the order of interior positions, all weights including any reflector last, and the common minimum in global mode. The reflector position is exactly zero. The default radius is $2^{-100}$ for each unknown. All boxes are checked for interior ordering and strictly positive weights. The script verifies that a contraction maps the box strictly into itself. For the approximate inverse matrix $Y$, rounded decimal entries are treated as exact rationals. Each is enclosed by dyadics. Inaccurate numerical inverses can cause certification failure and cannot independently certify an answer.

Endpoint arithmetic rounds outward on the $2^{-420}$ grid. Positive square roots use integer floor and an upward increment. Nonnegative exponential arguments are reduced by powers of two to at most one, and Horner evaluation through degree 120 is enclosed with remainder less than $2/121!$. The negative exponential uses reciprocation. All transcendental evaluations in the proof use these enclosures. Displayed decimal values are individually checked to within one unit at the last displayed place. A rounded copy of a law is not guaranteed to preserve prescribed equalities exactly.

The script outputs rational upper bounds $b=\|Yf(c)\|_\infty$ and $q=\sup_X\|I-Yf'(x)\|_\infty$, using induced row-sum norm for matrices. It requires $b+q\rho<\rho$ with box radius $\rho$. The four examples satisfy $b<2^{-180}$ and $q<2^{-50}$. This is a computer-assisted local existence check conditional on the supplied code and the mathematical formulas. Classification of the stationary points and exclusion of extra minimizers then use the paper's analytic zero bounds. No claim of uniqueness outside the certified boxes is made.
