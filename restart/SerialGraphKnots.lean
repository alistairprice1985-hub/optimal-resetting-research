import SerialGraph

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Degree FirstStep Transient FiniteChain
namespace SerialGraph
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- A certificate supplying the exact premises of the finite-chain
theorems and strict positivity of the initial distribution. -/
structure Ready (H : Mat R) (xs : List Nat) (p : Nat → R → R) (n : Nat) : Prop where
  length : xs.length = n
  distinct : xs.Nodup
  smoothH : ∀ i j, Good (H i j)
  smoothP : ∀ i, Good (p i)
  norm : normalized p xs
  valid : ∀ t, -1 ≤ t → t ≤ 1 → Physical H xs p t
  full : ∀ t, -1 ≤ t → t ≤ 1 → ∀ i ∈ xs, 0 < p i t

def fixed (ws : List R) := law (fun _ => ws)

variable {a r t M : R} {n : Nat} {ws : List R}

theorem ready (ha : 0 < a) (len : ws.length = n)
    (pos : ∀ v ∈ ws, 0 < v) (sum : ws.sum = 1) :
    Ready (graph a n) (states n) (fixed ws) n := by
  let w := fun (_ : R) => ws
  exact ⟨size n,nd n,goodGraph a n,fun _ => Good.const _,
    normal (w:=w) (fun _ => len) (fun _ => sum),
    fun t _ _ => physical (w:=w) (t:=t) ha len pos,
    fun t _ _ _ hi => positiveWeight (w:=w) (t:=t) len pos hi⟩

theorem fixedMean (ha : 0 < a) (len : ws.length = n)
    (pos : ∀ v ∈ ws, 0 < v) (sum : ws.sum = 1) (t : R) (hr : 0 ≤ r)
    (h : steps a r M 0 ws = M) :
    mean (graph a n) (states n) (fixed ws) t r = M :=
  meanEq (w:=fun _ => ws) ha hr (fun _ => len) (fun _ => sum) pos h

/-- The generator depends only on the degree. The numerator of the
unit-level gap can be prescribed up to a positive factor, even at zero. -/
theorem interpolate (hd : 1 ≤ n) {p : R → R} (hp : Universal.Norm n 3 p)
    (hn : p (-1) = (-1:R)^n) :
    let H := graph (Universal.rate (R:=R) n) (n+1)
    let xs := states (n+1)
    0 < Universal.eps (R:=R) n ∧ ∃ ws : List R, ws.length = n+1 ∧
      Ready H xs (fixed ws) (n+1) ∧
      ∀ t r : R, 0 ≤ r → ∃ A : R, 0 < A ∧
        (mean H xs (fixed ws) t r - 1)*A = Universal.eps n*p r := by
  obtain ⟨ha,he,ws,M,len,pos,sum,u,gap⟩ := Prescription.interpolate hd hp hn
  refine ⟨he,ws,len,ready ha len pos sum,?_⟩
  intro t r hr
  rw [fixedMean ha len pos sum t hr ((u r hr (M r)).mpr rfl)]
  exact gap r hr

/-- Repeated, nonnegative knots encode arbitrary unit-level patterns.
The equality characterizes the full unit-level set and the inequality
gives the side of the level on every complementary interval. -/
theorem crossings (ks : List R) (l : 1 ≤ ks.length) (nn : ∀ x ∈ ks, 0 ≤ x) :
    let H := graph (Universal.rate (R:=R) ks.length) (ks.length+1)
    let xs := states (ks.length+1)
    ∃ ws : List R, ws.length = ks.length+1 ∧ Ready H xs (fixed ws) (ks.length+1) ∧
      ∀ t r : R, 0 ≤ r → (mean H xs (fixed ws) t r = 1 ↔ r ∈ ks) ∧
        (1 ≤ mean H xs (fixed ws) t r ↔ 0 ≤ Prescription.factors ks r) := by
  obtain ⟨ha,ws,M,len,pos,sum,u,gap⟩ := Prescription.crossings ks l nn
  refine ⟨ws,len,ready ha len pos sum,?_⟩
  intro t r hr
  rw [fixedMean ha len pos sum t hr ((u r hr (M r)).mpr rfl)]
  exact gap r hr

/-- One concrete generator for all prescribed positive optimizer lists
of a given size, with the option to include the endpoint. -/
theorem prescribed (k : Nat) (z : Bool) (nonempty : 1 ≤ k + z.toNat) :
    let N := 2*k+z.toNat+1
    ∃ a : R, 0 < a ∧ ∀ ks : List R, ks.length=k → (∀ x ∈ ks, 0 < x) →
      ∃ ws : List R, ws.length=N ∧ Ready (graph a N) (states N) (fixed ws) N ∧
      ∀ t : R, let f := mean (graph a N) (states N) (fixed ws) t
      (∀ r, 0 ≤ r → 1 ≤ f r ∧ (f r = 1 ↔ r ∈ ks ∨ (z=true ∧ r=0))) ∧
      (∃ r, 0 < r ∧ 1 < f r) ∧
      ∀ r, Sharp.Minimizes f r ↔ r ∈ ks ∨ (z=true ∧ r=0) := by
  obtain ⟨a,ha,P⟩ := Prescription.prescribed (R:=R) k z nonempty
  refine ⟨a,ha,?_⟩
  intro ks l pos
  obtain ⟨ws,M,len,hp,sum,u,val,⟨x,hx,high⟩,mini⟩ := P ks l pos
  refine ⟨ws,len,ready ha len hp sum,?_⟩
  intro t
  have eq (r : R) (hr : 0 ≤ r) :=
    fixedMean ha len hp sum t hr ((u r hr (M r)).mpr rfl)
  dsimp only
  refine ⟨?_,⟨x,hx,?_⟩,fun r => (minimizesEq eq r).trans (mini r)⟩
  · intro r hr; rw [eq r hr]; exact val r hr
  · rw [eq x (by grind)]; exact high

/-- A comparison with *any* admissible competitor having the required
unit-level minima and a nonconstant mean. Distinct knots make the
number of transient states of the witness minimal. -/
theorem optimalSize (ks : List R) (z : Bool) (nonempty : 1 ≤ ks.length + z.toNat)
    (distinct : ks.Nodup) (pos : ∀ x ∈ ks, 0 < x) :
    let N := 2*ks.length+z.toNat+1
    (∃ (a : R) (ws : List R), 0 < a ∧ Ready (graph a N) (states N) (fixed ws) N ∧
      (∃ r, 0 < r ∧ 1 < mean (graph a N) (states N) (fixed ws) 0 r) ∧
      ∀ r, Sharp.Minimizes (mean (graph a N) (states N) (fixed ws) 0) r ↔
        r ∈ ks ∨ (z=true ∧ r=0)) ∧
    ∀ (H : Mat R) (xs : List Nat) (p : Nat → R → R) (t m : R),
      (∀ i j, Good (H i j)) → xs.Nodup → (∀ i, Good (p i)) → normalized p xs →
      Physical H xs p t → (∀ r, 0 ≤ r → m ≤ mean H xs p t r) →
      (∃ r, 0 ≤ r ∧ mean H xs p t r ≠ m) → (∀ r ∈ ks, mean H xs p t r = m) →
      (z=true → mean H xs p t 0 = m) → N ≤ xs.length := by
  constructor
  · obtain ⟨a,ha,p⟩ := prescribed (R:=R) ks.length z nonempty
    obtain ⟨ws,_,ok,h⟩ := p ks rfl pos
    exact ⟨a,ws,ha,ok,(h 0).2⟩
  · intro H xs p t m hh nd' hp norm ok lo ne vals ep
    exact minimumSize H hh xs nd' p hp norm t ok m lo ne ks distinct
      (fun r hr => ⟨pos r hr,vals r hr⟩) z.toNat (by cases z <;> simp_all)

#print axioms interpolate
#print axioms crossings
#print axioms prescribed
#print axioms optimalSize
end SerialGraph
