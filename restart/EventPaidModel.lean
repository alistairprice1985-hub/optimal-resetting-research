import EventPaidClock
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Degree FirstStep Transient FiniteChain
namespace EventPaid
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 950000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {S : R → R} {p : Nat → R} {A : Matrix R} {xs : List Nat} {r : R}

/-- A mass or mean defined by finite-horizon upper and lower sums.
There is no explicit rate quotient in this definition. -/
def Integral (W V : R → R) (v : R) :=
  ∃ F, Bracket W V F ∧ AtInfinity F v

theorem AtInfinity.le {F G : R → R} {a b : R}
    (h : AtInfinity F a) (k : AtInfinity G b) (eq : ∀ t, 0 ≤ t → F t=G t) :
    a ≤ b := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨T,u,p⟩ := h (a-b) (by grind)
  obtain ⟨V,w,q⟩ := k 1 zero_lt_one
  have := p (T+V) (by grind)
  have := q (T+V) (by grind)
  have := eq (T+V) (by grind)
  grind

theorem Integral.unique {W V : R → R} {a b : R} (h : Integral W V a)
    (k : Integral W V b) {F : R → R} (same :
      ∀ G, Bracket W V G → ∀ t, 0 ≤ t → G t=F t) : a=b := by
  obtain ⟨U,hu,tu⟩ := h
  obtain ⟨Y,hy,ty⟩ := k
  have e : ∀ t, 0 ≤ t → U t=Y t :=
    fun t ht => (same _ hu t ht).trans (same _ hy t ht).symm
  have := tu.le ty e
  have := ty.le tu (fun t ht => (e t ht).symm)
  grind

/-- Rowwise holding mean and two winner masses specified only by
survival integrals. The winner integrators use the two possible orders
of the independent clocks. -/
structure Clocks (S : R → R) (xs : List Nat) (A : Matrix R) (r : R)
    (wait jump restart : Nat → R) : Prop where
  area : ∀ i ∈ xs, Integral (fun t => t) (fun t => S ((A i i+r)*t)) (wait i)
  ordinary : ∀ i ∈ xs, Integral (cdf S (A i i)) (fun t => S (r*t)) (jump i)
  reset : ∀ i ∈ xs, Integral (cdf S r) (fun t => S (A i i*t)) (restart i)

theorem clocksExist (hc : CompleteUnit R) (work : Works xs A) (hr : 0 ≤ r) :
    ∃ S : R → R, Survival S ∧ ∃ w j q : Nat → R, Clocks S xs A r w j q := by
  obtain ⟨S,s⟩ := survivalExists hc
  refine ⟨S,s,holding A r,fun i => A i i*holding A r i,fun i => r*holding A r i,?_⟩
  constructor <;> intro i hi
  · obtain ⟨_,_,_,_,_,a,_,e⟩ := stateClock hc s work hr hi
    exact ⟨_,a,e⟩
  · have h := (stateClock hc s work hr hi).2.1
    exact ⟨_,h.1,h.2.2⟩
  · have h := (stateClock hc s work hr hi).2.2.1
    exact ⟨_,h.1,h.2.2⟩

variable {wait jump restart : Nat → R}

theorem Clocks.values (cl : Clocks S xs A r wait jump restart)
    (hc : CompleteUnit R) (s : Survival S) (work : Works xs A) (hr : 0 ≤ r)
    (i : Nat) (hi : i ∈ xs) :
    wait i=holding A r i ∧ jump i=A i i*holding A r i ∧ restart i=r*holding A r i := by
  obtain ⟨_,a,b,_,_,c,cu,ce⟩ := stateClock hc s work hr hi
  exact ⟨(cl.area i hi).unique ⟨_,c,ce⟩ cu,
    (cl.ordinary i hi).unique ⟨_,a.1,a.2.2⟩ a.2.1,
    (cl.reset i hi).unique ⟨_,b.1,b.2.2⟩ b.2.1⟩

/-- Inputs are the statewise holding means, winner probabilities,
ordinary jump kernel, reset law and charge distribution. -/
def elapsed (xs : List Nat) (wait jump restart : Nat → R) (ordinary : Matrix R)
    (p : Nat → R) (D : Charge R) : Nat → Nat → R
  | 0 => fun _ => 0
  | n+1 => fun i =>
    let x := elapsed xs wait jump restart ordinary p D n
    wait i + total xs (fun j =>
      jump i*ordinary i j*x j + restart i*p j*fresh D (x j))

theorem Clocks.eqReward (cl : Clocks S xs A r wait jump restart)
    (hc : CompleteUnit R) (s : Survival S) (work : Works xs A) (hr : 0 ≤ r)
    (p : Nat → R) (D : Charge R) (n : Nat) (i : Nat) (hi : i ∈ xs) :
    elapsed xs wait jump restart (kernel A p 0) p D n i = reward xs A p r 1 D n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    obtain ⟨w,j,q⟩ := cl.values hc s work hr i hi
    rw [elapsed,splitReward work hi]
    dsimp only
    rw [w,j,q,show (1:R)*holding A r i=holding A r i by grind]
    apply congrArg (fun v => holding A r i+v)
    apply congrTotal
    intro k hk
    rw [ih k hk]

/-- A complete implication from the clock and finite draw definitions
to the delayed finite-chain objective. -/
theorem fromClocks (hc : CompleteUnit R) (s : Survival S) (nd : xs.Nodup)
    {H : Mat R} {p : Nat → R → R} {t : R} (norm : normalized p xs)
    (ok : Physical H xs p t) (hr : 0 ≤ r)
    (cl : Clocks S xs (fun i j => H i j t) r wait jump restart) (D : Charge R) :
    let A := fun i j => H i j t
    let u := fun i => p i t
    Stopped xs (kernel A u 0) ∧
    Converges (fun n => avg xs u (elapsed xs wait jump restart (kernel A u 0) u D n))
      (withDelay H xs p t D.cost r) := by
  let u := fun i => p i t
  let A := fun i j => H i j t
  have mass : avg xs u (fun _ => 1)=1 := by
    have h := norm t
    rw [blendTotal] at h
    exact h
  have eq : (fun n => avg xs u (elapsed xs wait jump restart (kernel A u 0) u D n)) =
      expected xs A u r 1 D := by
    funext n
    unfold expected avg
    apply congrTotal
    intro i hi
    rw [cl.eqReward hc s ok.escape hr u D n i hi]
  refine ⟨substochastic nd ok.escape ok.row mass ok.mass (by grind),?_⟩
  rw [eq]
  exact (limits hc nd norm ok hr D).2.2.2

#print axioms clocksExist
#print axioms Clocks.values
#print axioms fromClocks
end EventPaid
