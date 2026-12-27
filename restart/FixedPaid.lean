import FixedPad
import FixedIVT
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper Mixture Critical
namespace Fixed
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {d m n : Nat} {B C D a x y : R} {p q f g : R → R}
open FirstStep Transient Degree
variable {δ A r t : R}
variable {xs : List R} {z : Bool} {h c : R}

theorem paidPolynomial (u : Bound (n+2) C p) (v : 0 < p 1) :
    ∃ j B, 0 < B ∧ Bound (n+1) B j ∧
    ∀ r, 0 ≤ r → j (chart r)+(1+r)=(2+r)*(p 1)⁻¹*p (chart r) := by
  obtain ⟨q,b,e⟩ := dropOne u (a:=1) (by grind) (le_refl _)
  have i := inv_pos_iff.mpr v
  have t := Universal.times b (x:=-(p 1)⁻¹) (X:=(p 1)⁻¹) (by grind) (by grind)
  refine ⟨_,_,?_,Mixture.plus (Universal.constant (n+1) (x:=(1:R)) (B:=1) (by grind) (by grind)) t,?_⟩
  · have := bpos t; grind
  intro r rp
  have y := (chartInfo rp).1
  have inv := Field.inv_mul_cancel (show p 1 ≠ 0 by grind)
  have := congrArg (· * ((p 1)⁻¹*q (chart r))) y
  have := congrArg (· * (2+r)) inv
  rw [e (chart r)]
  grind

theorem budgetH (d : Nat) (bp : 0 < B) (cp : 0 < C) :
    ∃ ρ, 0 < ρ ∧ ∀ h, 0 < h → h < ρ →
      h*C ≤ B ∧ 8*((d:R)+1)*(h*C) < 1 ∧ 2*h < 1 := by
  obtain ⟨t,k,u,v⟩ := tiny2 C (8*((d:R)+1)*C) bp (zero_lt_one (R:=R))
  obtain ⟨s,p,q,w⟩ := tiny2 1 2 k (zero_lt_one (R:=R))
  refine ⟨s,p,?_⟩
  intro h hp hl
  have := mul_lt_mul_of_pos_right (show h < t by grind) cp
  have := mul_lt_mul_of_pos_right (show h < t by grind)
    (mul_pos (show 0 < 8*((d:R)+1) by have := natpos (R:=R) d; grind) cp)
  grind

theorem paid (hc : CompleteUnit R) (s : Safe (n+1) δ) (ap : 0 < A)
    (u : ∀ x ∈ xs, 0 ≤ x) (k : 2*xs.length+z.toNat ≤ n+2) :
    ∃ ρ : R, 0 < ρ ∧ ∀ h, 0 < h → h < ρ →
      ∃ m, 0 < m ∧ Reach (n+1) δ A h m xs z := by
  obtain ⟨B,b,v⟩ := available s ap
  have tp := terminal u z
  obtain ⟨p,C,cp,w,eq⟩ := paidPolynomial (contactBound u k) tp
  obtain ⟨ρ,rp,bud⟩ := budgetH (n+1) b cp
  refine ⟨ρ,rp,?_⟩
  intro h hp hl
  obtain ⟨g,i,j⟩ := bud h hp hl
  have r := Universal.times w (X:=h) (x:=h) (by grind) (by grind)
  obtain ⟨a,c,l,q,p1,p2,p3,_⟩ := anchor hc r i
  obtain ⟨y,f,m,u1⟩ := v _ a c h (mono r g) l q p1 p2 p3
  refine ⟨1+c-h,by grind,y,m,physical s y m.pos,?_⟩
  intro x hx
  obtain ⟨q1,q2⟩ := u1 x hx
  have t := congrArg (h * ·) (eq x hx)
  rw [←(shape u z).eq x hx]
  exact cross q1 (mul_pos hp (mul_pos (show 0 < 2+x by grind) (inv_pos_iff.mpr tp)))
    (by grind) ((shape u z).nn x hx)

#print axioms paid
end Fixed
