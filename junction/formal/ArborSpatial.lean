import ArborOrient
import RegLeaf
import LowArm
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short.Vol Short.RI
namespace Arbor
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}
variable {N i j : Nat} {L M X Y E W α β : R}
variable {F G f g u h ρ : R → R}

open Short.Green
variable {p : Short.RI.Segment ρ L K}

theorem solverBound (d : Solver p) (hs : 0<s) :
    ∀ x, Inside L x → (d.f s).val x≤1 := by
  obtain ⟨u,h,a,z,_⟩ := d.traces (le_of_lt hs)
  have t := homogeneousEdge h
  have hc := p.complete
  have q : Arbor.Edge L (fun x => 1-(d.f s).val x) (fun x => 0-u x) := by
    refine ⟨le_of_lt p.len,(Pr.const hc _).minus t.value hc,
      _,s,(Pr.const hc _).minus t.deriv hc,hs,?_⟩
    intro x i k
    have := mul_nonneg (mul_nonneg (le_of_lt hs) (show 0≤ρ x-1 by
      have := p.speed.floor _ i; grind)) (show 0≤(d.f s).val x by grind)
    grind
  have r := (q.start hc (by intro; grind)).2 (by grind)
  intro x i
  have := r _ i
  grind

theorem quadraticLower (hc : CompleteUnit R) (j : Inside L x)
    (q : Pr L G g) (k : ∀ t, Inside x t → a+b*t+c*t^2≤g t) :
    6*a*x+3*b*x^2+2*c*x^3 ≤ 6*(G x-G 0) := by
  have v := (Pr.ident (L:=L) hc)
  have r := v.product v hc
  have s := r.product v hc
  have f := ((v.scale hc (6*a)).plus (r.scale hc (3*b)) hc).plus (s.scale hc (2*c)) hc
  have u := down ((q.scale hc 6).minus f hc) hc (le_refl _) j.1 j.2 (a:=0) (by
    intro t l i
    have := k _ ⟨l,i⟩
    unfold flux
    grind)
  grind

theorem spatial (d : Solver p) (hs : 0<s) : YLow.Spatial K (d.model.X s) := by
  let F := d.f s
  let U := (p.tail F).val
  have hc := p.complete
  have l := le_of_lt p.len
  have z := d.agrees (le_of_lt hs) F (d.equation _ (le_of_lt hs) one)
  have v : (d.model.X s).v=U 0 := by
    change d.model.rho s=(p.tail F).val 0
    rw [z,p.tailL,jsym]
    rfl
  have t : ∀ x, Inside L x → U 0-U x≤K*x := by
    intro x i
    have w := down (p.tailD F) hc (le_refl _) i.1 i.2 (a:=-K) (by
      intro y a b
      have j : Inside L y := ⟨a,le_trans b i.2⟩
      have := mul_le_mul_of_nonneg_left (solverBound d hs y j) (p.nn _ j)
      have := p.upper _ j
      unfold F
      grind)
    unfold U
    grind
  let X := (d.model.X s).v*K⁻¹
  have n := (d.model.tail (le_of_lt hs)).nn
  have k := p.bound
  have u : K*X=(d.model.X s).v := by
    unfold X
    rw [CommSemiring.mul_comm _ K⁻¹,←Semiring.mul_assoc,Field.mul_inv_cancel (by grind),Semiring.one_mul]
  have i : Inside L X := by
    have j := t L ⟨l,le_refl _⟩
    have y : U L=0 := p.tailR _
    exact ⟨mul_nonneg n (le_of_lt (inv_pos_iff.mpr k)),(mul_le_mul_iff_of_pos_left k).mp (by grind)⟩
  refine ⟨X,U,u,fun y a b => by rw [v]; exact t y ⟨a,le_trans b i.2⟩,?_⟩
  intro a b c h
  have f := jd hc (regularC 1) (p.tail F) (p.tail F)
  have g := quadraticLower hc i f (a:=a) (b:=b) (c:=c) (fun t j => by
    have := h _ j.1 j.2
    unfold mult
    unfold U at this
    grind)
  have y := down f hc i.1 i.2 (le_refl _) (a:=0)
    (fun t _ _ => by have := sq_nonneg (a:=U t); unfold U at this; unfold mult; grind)
  rw [jzero hc (regularC 1) l] at g
  change _ ≤ 6* -(-J (fun _ => 1) (p.tail F) (p.tail F) L)
  grind

#print axioms spatial

end Arbor
