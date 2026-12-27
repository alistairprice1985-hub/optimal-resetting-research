import SkylineDef
import PrismAdmittance
import SpecMixture
import RegSign
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short.Vol Short.RI
open Arbor Short.Taylor YLow
namespace Prism
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}
variable {N i j : Nat} {L M X Y E W α β : R}
variable {F G f g u h ρ : R → R}

variable {w₀ w₁ w₂ : R → R} {m : Nat → R → R}
variable {U V P Q : R → Jet R} {j₀ j₁ : Jet R}
variable {α₀ : Nat → R}
open Bridge DiskProof
variable [Euclidean R] {δ : R} {p₁ s₁ v₁ w₃ : Map R}
variable {T T₁ T₂ : R → High.Block R} {φ φ₁ φ₂ : R → R}

theorem upAtom (h : 0<t) (l : t≤r) (i : 0<a) (j : 0≤b) :
    t*(b*(a+t)⁻¹)≤r*(b*(a+r)⁻¹) := by
  have u := Field.mul_inv_cancel (show a+t≠0 by grind)
  have v := Field.mul_inv_cancel (show a+r≠0 by grind)
  have y := mul_le_mul_of_nonneg_right l (mul_nonneg (le_of_lt i) j)
  apply (mul_le_mul_iff_of_pos_left (mul_pos (show 0<a+t by grind) (show 0<a+r by grind))).mp
  rw [show (a+t)*(a+r)*(t*(b*(a+t)⁻¹))=(a+r)*t*b*((a+t)*(a+t)⁻¹) by grind,
    show (a+t)*(a+r)*(r*(b*(a+r)⁻¹))=(a+t)*r*b*((a+r)*(a+r)⁻¹) by grind,u,v]
  grind

theorem Load.rising (p : Load L K ρ U) (hk : 0<K) (h : 0<t) (l : t≤r) :
    0≤t*(U t).v ∧ t*(U t).v≤r*(U r).v := by
  have g := lt_of_lt_of_le h l
  rcases p.actual _ h with ⟨e,f⟩|⟨v,q,_⟩
  · rcases p.actual _ g with ⟨_,j⟩|⟨y,_,_⟩
    · rw [f,j]; simp only [High.zeroJ]; grind
    have := y.len; grind
  have o := le_of_lt (mul_pos hk h)
  have s := le_of_lt (mul_pos hk g)
  have y := mul_le_mul_of_nonneg_left l (le_of_lt hk)
  have a := High.transferSum (a:= -(K*t)) (b:=K*r) (c:=0)
    (v.termNN o) (v.termNN s) (v.termNN s) (q.modes o) (q.modes s) (q.modes s)
    (by intro i; have := upAtom (mul_pos hk h) y (v.polesPos i) (v.weightNN i)
        unfold Short.RI.Segment.term; grind)
  have c := Field.inv_mul_cancel (show K≠0 by grind)
  rw [←Semiring.mul_assoc K⁻¹ K t,←Semiring.mul_assoc K⁻¹ K r,c,Semiring.one_mul,Semiring.one_mul] at a
  rw [p.agrees q h,p.agrees q g]
  refine ⟨le_of_lt (mul_pos h (q.rhoPositive (le_of_lt h))),?_⟩
  have b (x z : R) : K*x*(K⁻¹*z)=x*z := by
    rw [show K*x*(K⁻¹*z)=K⁻¹*K*(x*z) by grind,c,Semiring.one_mul]
  rw [show -(K*t)*(K⁻¹*q.model.rho t)= -(K*t*(K⁻¹*q.model.rho t)) by grind,b,b] at a
  grind

#print axioms Load.rising

end Prism
