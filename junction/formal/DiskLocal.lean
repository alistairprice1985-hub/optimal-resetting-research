import DiskGlue
import DiskDivide
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace DiskProof
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

variable {u : Nat → R} {F : Plane R}

open Classical in
noncomputable def mult (u : Nat → R) (x y : R) : Nat → Nat
  | 0 => 0
  | n+1 => if u n = x ∧ y = 0 then mult u x y n + 1 else mult u x y n

theorem regularRad (Z r a : R) : Regular Z r (rad a) := by
  have e : rad a = norm (fun x _ => -a+1*x) (fun _ y => 1*y) := by
    funext x y; unfold rad norm; grind
  rw [e]
  exact Regular.affine _ _

theorem radPos (h : ¬ (z=x ∧ y=0)) : 0 < rad z x y := by
  have p : ∀ t : R, t ≠ 0 → 0 < t^2 := by
    intro t ht
    by_cases k : 0 < t
    · have := mul_pos k k; grind
    have := mul_pos (show 0 < -t by grind) (show 0 < -t by grind); grind
  have := sq_nonneg (a:=x-z)
  have := sq_nonneg (a:=y)
  unfold rad
  by_cases k : y = 0
  · have := p (x-z) (by grind); grind
  have := p y k; grind

/-- Factor off precisely the zeros located at the current point. -/
theorem numSplit (Z : R) (hr : 0 < r) (u : Nat → R) (x y : R) (n : Nat) :
    ∃ g, Regular Z r g ∧ (∀ i j, Cont g i j) ∧ 0 < g x y ∧
      ∀ i j, Num r u n i j = (rad x i j)^(mult u x y n) * g i j := by
  classical
  have rr : 0 < r^2 := by have := mul_pos hr hr; grind
  induction n with
  | zero =>
    refine ⟨_,Regular.const 1,(fun _ _ => Cont.const 1),zero_lt_one,?_⟩
    intro i j
    simp only [Num,Count.prod,mult,Semiring.pow_zero]; grind
  | succ n ih =>
    obtain ⟨g,k,reg,p,e⟩ := ih
    by_cases v : u n=x ∧ y=0
    · refine ⟨_,k.mul (Regular.const (r^2)),(fun i j => (reg i j).mul (Cont.const _)),mul_pos p rr,?_⟩
      intro i j
      change Num r u n i j * Count.num r (u n) i j = _
      rw [mult,if_pos v,Semiring.pow_succ,e,v.1]
      unfold Count.num rad
      grind
    have h := (Regular.const (r^2)).mul (regularRad Z r (u n))
    refine ⟨_,k.mul h,(fun i j => (reg i j).mul ((Cont.const _).mul (radCont _))),mul_pos p (mul_pos rr (radPos v)),?_⟩
    intro i j
    change Num r u n i j * Count.num r (u n) i j = _
    rw [mult,if_neg v,e]
    unfold Count.num rad; grind

/-- Only the local Taylor factor at the current point is requested.
    Unrelated zeros do not enter, and repeated zeros are counted. -/
def LocalData (Z r : R) (u : Nat → R) (n : Nat) (F : Plane R) :=
  ∀ x y, rad Z x y ≤ r^2 → ∃ g,
    Near x y (fun i j => Cont g i j ∧ F i j = (rad x i j)^(mult u x y n)*g i j) ∧
    (rad Z x y < r^2 → LogJet g x y)

theorem LocalData.deflate (p : 0 < r) (e : LocalData Z r u n F) :
    Deflated Z r u n F := by
  apply patch p
  intro x y h
  obtain ⟨f,z,q⟩ := e x y h
  obtain ⟨g,t,reg,v,eq⟩ := numSplit Z p u x y n
  refine ⟨fun a b => f a b*(g a b)⁻¹,?_,fun l => (q l).mul ((t.jet x y l).inv v)⟩
  apply (z.and ((reg x y).lower v)).imp
  intro i j b
  refine ⟨b.1.1.mul ((reg i j).inv b.2),?_⟩
  rw [b.1.2,eq]
  have := Field.inv_mul_cancel (a:=g i j) (by grind)
  grind

#print axioms LocalData.deflate

end DiskProof
