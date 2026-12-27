# Finite sharpness criterion

`ShapeTest.Frame.sharp` proves an existence theorem for a supplied family of objectives with a finite list of inequalities. The conclusion `ShapeTest.Two` means that the global minimizing set on the entire nonnegative half-line is exactly zero and one positive stationary rate. The initial derivative and the positive minimum's second derivative are both strictly positive.

The implementation uses Std on Lean 4.28 with the existing ordered-field, completeness (`CompleteUnit`), curve (`Short.Curve`) and Stieltjes interfaces. `Frame` lists the estimates the physical construction has to supply. It does not presume a tie, a change in the number of minima, a special parameter with a stationary point, or uniqueness of such a point.

## Mapping to a band construction

Normalize by the long-arm mass times its path prefactor, and write the objective as

    F = P + μ X U + (Y + B r W U) V.

Here U,V are the normalized short and long responses, with Jensen parameters p,q. For the notation of correction.tex, μ=m/(kn), B=bm, n is the unscaled long mass, k its path prefactor, P is the normalized path contribution and Z=P(0). The path factors X,Y start at 1 and W(r) ≥ 1 + a r. The margin is h=p−a>0. A parameter y in [0,T] varies the band factor θ(y), ending at 1−4ζ. The middle rate interval is [d,d+L]. The designated final test rate is d+rate0.

* `ShapeTestBounds.lean` proves the low-rate increase and the high-rate exclusion by clearing the two Jensen denominators. The proof tolerates the initial loss of order μ p r by using the excess from B−q. In particular it needs no extra comparison of p to the initial path slope of X.
* `ShapeTestMargin.lean` uses the weighted second derivative W F″+2 W′ F′. Its strict positivity on the middle interval follows from the tail inequality on U, a square, and errors of size ε on the rescaled jets. `Close` requires just a lower bound on the second derivative error.
* `ShapeTestTransition.lean` treats the changing gap to the endpoint value on the compact interval. The continuous minimum crosses zero, while the outer bounds exclude both ends of the interval. The strict weighted derivative inequality isolates the positive minimizing rate.
* `ShapeTest.lean` combines the pieces. `Frame.start` and `Frame.finish` derive the two signs from the supplied endpoint estimates, with a Jensen estimate at the initial parameter.

These are implications from finite bounds. Verifying the hypotheses on an actual family of spatial coefficients, including parameter stability, the far inequality and the approximation errors, remains analytical work. The separate `Coexist` modules concern a specific numerical witness. For the obstruction on the opposite side of the threshold see inverse-arm.md.

With the repository dependencies compiled, run from this directory

    export LEAN_PATH=.:../../restart
    for name in ShapeTestBounds ShapeTestMargin ShapeTestTransition ShapeTest
    do
      lean -j 2 -o "$name.olean" "$name.lean" || exit 1
    done

The endpoint prints its axiom dependencies. Only standard Lean axioms occur.
