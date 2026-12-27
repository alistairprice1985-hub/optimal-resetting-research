import EventPaid
import SerialGraphDelay

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Degree FirstStep Transient FiniteChain
namespace EventPaid
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {H : Mat R} {xs : List Nat} {p : Nat → R → R} {t r : R}

def Tail (d : R) (s : Nat → R) (a : R) :=
  ∀ n, 0 ≤ a-s n ∧ a-s n ≤ (1-d)^n*a

theorem Tail.scaleBy {d a b : R} {s u : Nat → R} (h : Tail d s a) (hb : 0 ≤ b)
    (e : ∀ n, u n=b*s n) : Tail d u (b*a) := by
  intro n
  rw [e n]
  have := mul_nonneg hb (h n).1
  have := mul_le_mul_of_nonneg_left (h n).2 hb
  grind

theorem Tail.limit {d a : R} {s : Nat → R} (h : Tail d s a) (hc : CompleteUnit R)
    (hd : 0 < d) (hu : d < 1) (ha : 0 ≤ a) : Converges s a := by
  by_cases hp : 0 < a
  · exact geometric hc hd hu hp _ h
  have e : a=0 := by grind
  intro ε he
  exact ⟨0,fun n _ => by have := h n; rw [e] at this ⊢; grind⟩

/-- A common geometric bound for active time and every nonnegative
combination of active time and independent reset charges. -/
theorem common (hc : CompleteUnit R) (nd : xs.Nodup) (norm : normalized p xs)
    (ok : Physical H xs p t) (hr : 0 ≤ r) :
    let A := fun i j => H i j t
    let u := fun i => p i t
    let M := mean H xs p t r
    ∃ d : R, 0 < d ∧ d < 1 ∧ Tail d (active xs A u r) M ∧
      ∀ b : R, 0 ≤ b → ∀ D : Charge R, Tail d (expected xs A u r b D) ((b+r*D.cost)*M) := by
  let A := fun i j => H i j t
  let u := fun i => p i t
  have mass : avg xs u (fun _ => 1)=1 := by
    have q := norm t
    rw [blendTotal] at q
    exact q
  obtain ⟨st,x,hx,_,sol,_⟩ := embedded hc nd H p t r ok.escape.1 ok.row
    (necessity ok.escape) norm ok.mass hr
  have id : mean H xs p t r = avg xs u x := (sol _).mp (ok.sol nd norm hr)
  obtain ⟨d,hd,hu,tails⟩ := tailBound st (holdingPos ok.escape hr)
    (x:=x) (fun i hi => (hx i hi).1) (fun i hi => (hx i hi).2.1)
  have atail : Tail d (active xs A u r) (mean H xs p t r) := by
    intro n
    rw [id]
    let y := truncated xs (kernel A u r) (holding A r) n
    have e : avg xs u x-active xs A u r n = avg xs u (fun i => x i-1*y i) := by
      rw [avgLin]; unfold active y; grind
    rw [e]
    constructor
    · apply nonneg
      intro i hi
      have h : 0 ≤ x i-y i := (tails n i hi).1
      exact mul_nonneg (ok.mass i hi) (by grind)
    · unfold avg
      rw [←scale]
      apply totalLE
      intro i hi
      have h : x i-y i ≤ (1-d)^n*x i := (tails n i hi).2
      have := mul_le_mul_of_nonneg_left h (show 0 ≤ u i from ok.mass i hi)
      grind
  refine ⟨d,hd,hu,atail,?_⟩
  intro b hb D
  have hn := mul_nonneg hr D.nonnegative
  exact atail.scaleBy (b:=b+r*D.cost) (by grind) (expectedEq ok.escape mass hr b D)

/-- Separate limits for the active time, reset count, charge alone,
and full elapsed time including the final budgeted reset. -/
theorem limits (hc : CompleteUnit R) (nd : xs.Nodup) (norm : normalized p xs)
    (ok : Physical H xs p t) (hr : 0 ≤ r) (D : Charge R) :
    let A := fun i j => H i j t
    let u := fun i => p i t
    let M := mean H xs p t r
    Converges (active xs A u r) M ∧
    Converges (expected xs A u r 0 (constant 1 zero_le_one)) (r*M) ∧
    Converges (expected xs A u r 0 D) (r*D.cost*M) ∧
    Converges (expected xs A u r 1 D) (withDelay H xs p t D.cost r) := by
  obtain ⟨d,hd,hu,act,all⟩ := common hc nd norm ok hr
  have hm : 0 ≤ mean H xs p t r := by have := (ok.uniqueMean nd norm hr).1; grind
  have h := mul_nonneg hr D.nonnegative
  refine ⟨act.limit hc hd hu hm,?_,?_,?_⟩
  · have c := all 0 (by grind) (constant 1 zero_le_one)
    rw [constantCost,show 0+r*1=r by grind] at c
    exact c.limit hc hd hu (mul_nonneg hr hm)
  · have c := all 0 (by grind) D
    rw [show 0+r*D.cost=r*D.cost by grind] at c
    exact c.limit hc hd hu (mul_nonneg h hm)
  · rw [withDelay_eq]
    exact (all 1 zero_le_one D).limit hc hd hu (mul_nonneg (by grind) hm)

theorem paid (hc : CompleteUnit R) (nd : xs.Nodup) (norm : normalized p xs)
    (ok : Physical H xs p t) (hr : 0 ≤ r) (h : R → R) (D : Charge R) (eq : D.cost=h t) :
    Converges (expected xs (fun i j => H i j t) (fun i => p i t) r 1 D)
      (Delay.paid h (mean H xs p) t r) := by
  have q := (limits hc nd norm ok hr D).2.2.2
  rw [withDelay_eq,eq] at q
  exact q

open SerialGraph

/-- The same fixed serial witness has the asserted scaling when the
objective is required to be the limit of charged event truncations. -/
theorem sharpDelay (hc : CompleteUnit R) (m : Nat) :
    let N := m+2
    ∃ (a h : R) (ws : List R), 0 < a ∧ 0 < h ∧ 2*h < 1 ∧ ws.length=N ∧
      Ready (graph a N) (states N) (fixed ws) N ∧
      let f := Delay.paid (fun t => h-t) (mean (graph a N) (states N) (fixed ws))
      (∀ t, f t 0 = 1-h) ∧
      (∀ t r, 0 ≤ t → t ≤ h → 0 ≤ r → ∀ D : Charge R, D.cost=h-t →
        Converges (expected (states N) (fun i j => graph a N i j t)
          (fun i => fixed ws i t) r 1 D) (f t r)) ∧
      ∀ u : R, 0 < u → ∃ δ : R, 0 < δ ∧ ∀ t : R, 0<t → t<δ →
      t < h ∧ (∃ x, Sharp.Minimizes (f t) x) ∧
      ∀ x, Sharp.Minimizes (f t) x →
         0 < x ∧ x < u ∧
         -(u*t) ≤ ((m+2:Nat):R)*h*x^(m+1)-t*((1-h)*a*2^(m+1)) ∧
         ((m+2:Nat):R)*h*x^(m+1)-t*((1-h)*a*2^(m+1)) ≤ u*t := by
  obtain ⟨a,h,ws,ha,hp,hu,len,ok,_,base,lim⟩ := SerialGraph.delay hc m
  refine ⟨a,h,ws,ha,hp,hu,len,ok,base,?_,lim⟩
  intro t r ht hs hr D eq
  exact paid hc ok.distinct ok.norm (ok.valid t (by grind) (by grind)) hr
    (fun t => h-t) D eq

#print axioms common
#print axioms limits
#print axioms paid
#print axioms sharpDelay
end EventPaid
