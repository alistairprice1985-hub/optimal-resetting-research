import PaidKnotsDesign
import SerialGraphLocal

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper FiniteChain SerialGraph EventPaid Transient
open Prescription
namespace PaidKnots
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {N : Nat} {a h : R} {ws : List R}

def objective (N : Nat) (a h : R) (ws : List R) :=
  withDelay (graph a N) (states N) (fixed ws) 0 h

structure Witness (N : Nat) (a h : R) (ws : List R) : Prop where
  rate : 0 < a
  price : 0 < h
  small : h < 1
  size : ws.length = N
  full : ∀ v ∈ ws, 0 < v
  mass : ws.sum = 1
  physical : Ready (graph a N) (states N) (fixed ws) N

/-- For every finite law of independent nonnegative reset overheads
with the prescribed mean, the elapsed event budgets have the same
limit. The wait and both winning masses are specified only by their
survival integrals. -/
theorem Witness.events (w : Witness N a h ws) (hc : CompleteUnit R)
    (r : R) (hr : 0 ≤ r) :
    let A := fun i j => graph a N i j 0
    let u := fun i => fixed ws i 0
    (∃ S : R → R, Survival S ∧ ∃ v j b, Clocks S (states N) A r v j b) ∧
    (∃ D : Charge R, D.cost=h) ∧
    ∀ (S : R → R) (v j b : Nat → R), Survival S → Clocks S (states N) A r v j b →
    ∀ D : Charge R, D.cost=h →
      Converges (fun n => avg (states N) u
        (elapsed (states N) v j b (kernel A u 0) u D n)) (objective N a h ws r) := by
  have ok := w.physical.valid 0 (by grind) (by grind)
  have nn : 0 ≤ h := by have := w.price; grind
  refine ⟨clocksExist hc ok.escape hr,⟨constant h nn,constantCost h nn⟩,?_⟩
  intro S v j b s cl D eq
  have lim := (fromClocks hc s w.physical.distinct w.physical.norm ok hr cl D).2
  rw [eq] at lim
  exact lim

/-- A fixed generator supports any list of N nonnegative crossings.
The exact polynomial identity records repeated contacts. -/
theorem crossings (N : Nat) (ne : 1 ≤ N) :
    ∃ a : R, 0<a ∧ ∀ ks : List R, ks.length=N → (∀ x ∈ ks, 0 ≤ x) →
      ∃ (h : R) (ws : List R) (β : R) (A : R → R),
        Witness N a h ws ∧ 0<β ∧ Critical.Expr A ∧
        ∀ r : R, 0 ≤ r → 0<A r ∧
          (objective N a h ws r-(1-h))*A r=β*factors ks r ∧
          (objective N a h ws r=1-h ↔ r ∈ ks) ∧
          (1-h ≤ objective N a h ws r ↔ 0 ≤ factors ks r) := by
  cases N with
  | zero => omega
  | succ n =>
    obtain ⟨a,e,ha,he,mk⟩ := design n (zero_lt_one (R:=R))
    refine ⟨a,ha,?_⟩
    intro ks l nn
    obtain ⟨c,cp,cu,lead⟩ := knotLead ks l nn
    have norm := Prescription.normalized nn
    rw [l] at norm
    obtain ⟨hh,hu,ws,len,pos,sum,A,poly,gap⟩ := mk (factors ks) c cp cu lead norm
    have hp : 0 < price e c :=
      mul_pos he (Mixture.invPos (by have := mul_pos cp he; grind))
    let h := price e c*c
    refine ⟨h,ws,price e c,A,⟨ha,hh,hu,len,pos,sum,ready ha len pos sum⟩,hp,poly,?_⟩
    intro r hr
    obtain ⟨ap,eq⟩ := gap r hr
    let M := objective (n+1) a h ws r
    change (M-(1-h))*A r=price e c*factors ks r at eq
    have z := zeroIff nn r
    have sign := mul_le_mul_iff_of_pos_right (a:=0) (b:=M-(1-h)) ap
    have sign' := mul_le_mul_iff_of_pos_left (a:=0) (b:=factors ks r) hp
    refine ⟨ap,eq,?_,?_⟩
    · change M=1-h ↔ r ∈ ks
      have s := mul_le_mul_iff_of_pos_right (a:=M-(1-h)) (b:=0) ap
      have s' := mul_le_mul_iff_of_pos_left (a:=factors ks r) (b:=0) hp
      grind
    · change 1-h ≤ M ↔ 0 ≤ factors ks r
      grind

/-- Exactly 2k + z active states for prescribed positive global
minima and an optional additional optimum at zero. The generator is
chosen before the knots. Only the law and the overhead vary. -/
theorem prescribed (k : Nat) (z : Bool) (ne : 1 ≤ k+z.toNat) :
    let N := 2*k+z.toNat
    ∃ a : R, 0<a ∧ ∀ ks : List R, ks.length=k → (∀ x ∈ ks, 0<x) →
      ∃ (h : R) (ws : List R), Witness N a h ws ∧
        let M := objective N a h ws
        (∀ r, 0 ≤ r → 1-h ≤ M r ∧ (M r=1-h ↔ r ∈ ks ∨ (z=true ∧ r=0))) ∧
        (∃ r, 0<r ∧ 1-h < M r) ∧
        ∀ r, Sharp.Minimizes M r ↔ r ∈ ks ∨ (z=true ∧ r=0) := by
  let N := 2*k+z.toNat
  have hn : 1 ≤ N := by unfold N; omega
  obtain ⟨a,ha,mk⟩ := crossings (R:=R) N hn
  refine ⟨a,ha,?_⟩
  intro ks l pos
  have len : (withZero z ks).length=N := by rw [lengthKnots,l]
  have nn : ∀ x ∈ withZero z ks, 0 ≤ x := by
    intro x hx
    rcases (knotsMem z ks x).mp hx with m|m
    · have := pos x m; grind
    · grind
  obtain ⟨h,ws,β,A,w,_,_,gap⟩ := mk (withZero z ks) len nn
  let M := objective N a h ws
  have lo (r : R) (hr : 0 ≤ r) : 1-h ≤ M r :=
    (gap r hr).2.2.2.mpr (knotsNonneg z ks hr)
  have eq (r : R) (hr : 0 ≤ r) : M r=1-h ↔ r ∈ ks ∨ (z=true ∧ r=0) :=
    (gap r hr).2.2.1.trans (knotsMem z ks r)
  refine ⟨h,ws,w,fun r hr => ⟨lo r hr,eq r hr⟩,?_,?_⟩
  · obtain ⟨x,xp,larger⟩ := above ks
    have xn : x ∉ ks := by intro hx; have := larger x hx; grind
    have := lo x (by grind)
    have := eq x (by grind)
    refine ⟨x,xp,?_⟩
    change 1-h < M x
    grind
  · obtain ⟨y,hy⟩ : ∃ y, y ∈ withZero z ks := by
      cases e : withZero z ks with
      | nil => rw [e,List.length_nil] at len; omega
      | cons x xs => exact ⟨x,by simp⟩
    have y0 := nn y hy
    have yv := (eq y y0).mpr ((knotsMem z ks y).mp hy)
    intro r
    change Sharp.Minimizes M r ↔ _
    constructor
    · rintro ⟨hr,minr⟩
      have := minr y y0
      have := lo r hr
      exact (eq r hr).mp (by grind)
    · intro m
      have hr := nn r ((knotsMem z ks r).mpr m)
      have rv := (eq r hr).mpr m
      exact ⟨hr,fun x hx => by rw [rv]; exact lo x hx⟩

#print axioms Witness.events
#print axioms crossings
#print axioms prescribed
end PaidKnots
