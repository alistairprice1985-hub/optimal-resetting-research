# From serial designs to the finite chain

Lean 4.28 with Std verifies the bridge in the namespace `SerialGraph`. For a positive rate $a$, state $i=1,\ldots,N$ jumps to $i-1$ at rate 2 except at $N$, where its rate is $a$. Zero denotes absorption. The matrix `graph a N` is the negative transient generator. The initial and reset law uses the weights in ascending state order. The active mean is `FiniteChain.mean`, the determinant quotient with the checked first-step interpretation.

## Proof map

- [SerialGraph](SerialGraph.lean) proves the sparse matrix action, certifies transience using the zero-reset statewise times, and constructs the first-step vector. `meanEq` identifies any fixed point of the serial recursion with the quotient for every nonnegative rate.
- [SerialGraphKnots](SerialGraphKnots.lean) supplies a `Ready` certificate of state count, distinctness, parameter regularity, normalization, physical validity and full support on $-1\le t\le 1$. `interpolate` transfers normalized polynomial gap designs. `crossings` gives the unit-level set and signs for any nonempty list of nonnegative knots. `prescribed` fixes one generator before choosing the positive optimizer locations. `optimalSize` combines the construction with the general lower bound of $2k+z+1$ states for $k$ distinct positive global optima and optional endpoint $z\in\{0,1\}$ in a nonconstant model.
- [SerialGraphLocal](SerialGraphLocal.lean) proves `Ready.limit` for the event-truncated expectations. `prescribedLocal` proves there are no additional local minima, even at zero, for distinct inputs. It uses an ordered insertion argument and the finite-chain local count.
- [SerialGraphSharp](SerialGraphSharp.lean) verifies the affine selector for all controls, including normalization outside the physical interval. `instantaneous` transfers the sharp $N-2$ power for $N\ge 3$, with relative error tending uniformly to zero over all global minimizers of the perturbed problem.
- [SerialGraphDelay](SerialGraphDelay.lean) proves `paidBridge` and `delay` for a fixed law and generator with affine overhead $h-t$. The resulting power is $N-1$ for $N\ge 2$, with the leading coefficient of `Delay.exactDelay`.

The algebraic results use a linearly ordered field. The expectation limit, local count and asymptotic attainment results also use `Upper.CompleteUnit`. The polynomial interpolation statement records a positive factor pointwise, without asserting smoothness of that factor.

## Waiting times and reset charges

The namespace `EventPaid` builds the algebraic waiting-time model and derives the elapsed mean for a finite law of nonnegative delays. This includes any deterministic delay. Time spent in a delay is outside the active clock race.

- [EventPaidSurvival](EventPaidSurvival.lean) constructs the unit survival curve $S$ by taking the supremum of products of $1-u$ over partitions with steps $0\le u\le1$. Refinement at a cut proves memorylessness. [EventPaidClock](EventPaidClock.lean) proves uniqueness for nonnegative times.
- [EventPaidIntegral](EventPaidIntegral.lean) proves uniqueness from Stieltjes interval bounds. [EventPaidRace](EventPaidRace.lean) applies them to the tail integral and to the two winning events. For rates $a>0$ and $r\ge0$ the first-event survival is $S((a+r)t)$. The mass of ordinary wins by time $t$ is $a(1-S((a+r)t))/(a+r)$, and the reset mass uses $r$ instead of $a$. The holding mean is $1/(a+r)$. The interval bounds encode independence by multiplying each clock's interval mass by the other clock's survival at the right and left endpoints.
- [EventPaidModel](EventPaidModel.lean) specifies holding times and winner masses using those integrals without assuming rate ratios. `clocksExist` proves existence. `fromClocks` proves convergence of elapsed event truncations to `FiniteChain.withDelay` for any such inputs and any physical finite chain with a normalized law.
- [EventPaid](EventPaid.lean) charges only the reset branch, including self-resets. A fresh independent draw is a separate sum over a common law inside every reset continuation. [EventPaidLimit](EventPaidLimit.lean) proves one geometric error bound for all nonnegative price combinations. If the active mean is $M$, the expected reset count is $rM$, the expected charge is $rhM$ for mean delay $h$, and the elapsed mean is $(1+rh)M$. The theorem `sharpDelay` transfers the delay-only asymptotic to this interpretation of `Delay.paid`.

The distribution and event calculations use real-valued survival functions, finite sums and limits over a complete ordered field. They do not construct a continuous-time probability space or sample paths. The independent-clock and independent-draw conventions enter through the interval bounds and products of probabilities. General delay distributions of infinite support are outside this formalization.

## Checking

With the imported modules already compiled, run in this directory

```sh
for name in SerialGraph SerialGraphKnots SerialGraphLocal SerialGraphSharp SerialGraphDelay \
  EventPaid EventPaidLimit EventPaidSurvival EventPaidIntegral EventPaidRace EventPaidClock EventPaidModel
do
  LEAN_PATH=. lean -j 2 -o "$name.olean" "$name.lean" || exit 1
done
```

The repository runner `../verify.py` also discovers these modules. The reported dependencies for the main declarations are `propext`, `Classical.choice` and `Quot.sound`.
