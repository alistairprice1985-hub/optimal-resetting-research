import InverseArmGap
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper Short
namespace InverseArm
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {n K r s a b t z x u v w I L : R} {f q : R → R} {Z : R → Jet R}
variable {l : Integral R n} {β : R → R}
variable {J : R → Jet R} {C h σ : R} {Y : R → R}

/-- Normalized finite version of the growing reciprocal prefactor.
A quadratic correction is needed only where the linear term can be negative. -/
structure Growth (J : R → Jet R) (Y : R → R) (b C h σ : R) : Prop where
  cp : 1 ≤ C
  hp : 0 < h
  yp : ∀ x, 0 ≤ x → x ≤ b → 0 < Y x
  inc : ∀ x y, 0 ≤ x → x ≤ y → y ≤ b → Y x ≤ Y y
  init : (J 0).v ≤ C*σ*Y 0
  rise : ∀ x, 0 < x → x < b → Y x*(2*x-C*h) ≤ (J x).dd
  near : ∀ x, 0 < x → x < b → 2*x<C*h →
    (Y x)^2+C*Y x*(2*x-C*h) ≤ C*(J x).dd

namespace Growth
variable (g : Growth J Y b C h σ)
include g

theorem location (m : Contacts J Z a b) (hc : CompleteUnit R)
    (neg : ∀ x, 0 < x → x < b → (Z x).dd < 0) : a+b ≤ C*h := by
  have cp := g.cp
  have hp := g.hp
  have ap := m.lo
  have u := m.lt
  by_cases v : C*h ≤ 2*b
  · let z := C*h*(2:R)⁻¹
    have e : 2*z=C*h := by
      have := congrArg ((C*h)*·) (Field.inv_mul_cancel (show (2:R)≠0 by grind))
      unfold z; grind
    have zp : 0 ≤ z := by have := mul_pos (show 0<C by grind) hp; grind
    have zu : z ≤ b := by grind
    have y := g.yp z zp zu
    have j := m.locate hc (Y z) (Y z*C*h) (by
      intro x l r
      have p : 0 < x := by grind
      have := neg x p r
      have := g.rise x p r
      by_cases t : x ≤ z
      · have w := g.inc x z (le_of_lt p) t zu
        have := mul_nonneg (show 0 ≤ Y z-Y x by grind) (show 0 ≤ C*h-2*x by grind)
        grind
      have w := g.inc z x zp (by grind) (le_of_lt r)
      have := mul_nonneg (show 0 ≤ Y x-Y z by grind) (show 0 ≤ 2*x-C*h by grind)
      grind)
    apply (mul_le_mul_iff_of_pos_left y).mp; grind
  grind

theorem prefactor (m : Contacts J Z a b) (hc : CompleteUnit R)
    (neg : ∀ x, 0 < x → x < b → (Z x).dd < 0) : Y 0 < C^2*h := by
  obtain ⟨x,l,u,v⟩ := m.negative hc
  have xp := lt_of_le_of_lt m.lo l
  have d := lt_of_le_of_lt v (neg x xp u)
  have yp := g.yp x (le_of_lt xp) (le_of_lt u)
  have cp : 0 < C := by have := g.cp; grind
  have j := g.rise x xp u
  have z : 2*x < C*h := by
    apply (mul_lt_mul_iff_of_pos_left yp).mp; grind
  have k := g.near x xp u z
  have s : Y x < C^2*h := by
    apply (mul_lt_mul_iff_of_pos_left yp).mp
    have := mul_pos cp (show 0 < -(J x).dd by grind)
    have := mul_pos (mul_pos cp yp) xp
    grind
  exact lt_of_le_of_lt (g.inc 0 x (le_refl _) (le_of_lt xp) (le_of_lt u)) s

theorem floor (xp : 0 < x) (xu : x < b) : -(C^3*h^2) ≤ (J x).dd := by
  have cp : 0 < C := by have := g.cp; grind
  have yp := g.yp x (le_of_lt xp) (le_of_lt xu)
  by_cases v : 2*x<C*h
  · have := g.near x xp xu v
    apply (mul_le_mul_iff_of_pos_left cp).mp
    have := sq_nonneg (a:=Y x-C^2*h)
    have := mul_pos (mul_pos cp yp) xp
    have := mul_pos (mul_pos cp cp) (mul_pos yp g.hp)
    grind
  have := g.rise x xp xu
  have := mul_nonneg (le_of_lt yp) (show 0 ≤ 2*x-C*h by grind)
  have := mul_pos (mul_pos cp (mul_pos cp cp)) (mul_pos g.hp g.hp)
  grind

theorem obstruction (m : Contacts J Z a b) (hc : CompleteUnit R)
    (p : OnArm l β Z K b) (sp : 0 < σ) (eq : K*σ^2=1) (hu : h ≤ 1) :
    σ ≤ 16896*(C^3)^4*h^4 := by
  have neg (x : R) (l : 0<x) (u : x<b) : (Z x).dd < 0 := by
    obtain ⟨_,_,k⟩ := p x (le_of_lt l) (le_of_lt u)
    exact k.strict hc m.d l
  have c := g.cp
  have cp : 0 < C := by grind
  have c3 : C ≤ C^3 := by
    have := mul_le_mul_of_nonneg_right c (le_of_lt cp)
    have := mul_le_mul_of_nonneg_right c (le_of_lt (mul_pos cp cp))
    grind
  apply m.gap hc p sp eq (le_trans c c3) g.hp hu _ _ (fun _ => g.floor)
  · have := mul_lt_mul_of_pos_left (g.prefactor m hc neg) (mul_pos cp sp)
    have := g.init; grind
  have := g.location m hc neg
  have := m.lo
  have := mul_le_mul_of_nonneg_right c3 (le_of_lt g.hp)
  grind
end Growth
#print axioms Growth.obstruction
end InverseArm
