import SkylineTilt
import PrismLarge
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

theorem elastic {α : Nat → R} (hc : CompleteUnit R) (p : Short.Taylor.Entire α)
    (u : Realizes α U) (ht : 0<t) (q : t≤r) (ha : 0≤a) (h : a≤2) (s : r*(U r).d=a*(U r).v) :
    t*(U t).d≤a*(U t).v := by
  obtain ⟨j,g⟩ := tilt ht q ha h
  let D := (t*r^j)⁻¹*(t^j*a)
  have hr := lt_of_lt_of_le ht q
  have z := mul_pos ht (Moments.power_pos hr j)
  have v : 0≤D := mul_nonneg (le_of_lt (inv_pos_iff.mpr z))
    (mul_nonneg (High.pow_nn (le_of_lt ht) j) ha)
  have k : t*r^j*D=t^j*a := by
    unfold D
    rw [←Semiring.mul_assoc,Field.mul_inv_cancel (show t*r^j≠0 by grind),Semiring.one_mul]
  have nt := le_of_lt ht
  have nr := le_of_lt hr
  have d : ∀ i,0≤dterm α t i := fun i => mul_nonneg (p.nn i) (md_bound nt i).1
  have e : ∀ i,0≤dterm α r i := fun i => mul_nonneg (p.nn i) (md_bound nr i).1
  have b := Short.Taylor.combine hc d (p.pos nr) (unshift (u.grad t nt)) (u.val r nr) v
  have sign : ∀ i,0≤dterm α t i+D*term α r i := by
    intro i
    have := d i
    have := mul_nonneg v (p.pos nr i)
    grind
  have y := High.transferSum (a:= -(r^j*t)) (b:=r^j*a) (c:=t^j*r)
    sign (p.pos nt) e b (u.val t nt) (unshift (u.grad r nr)) (by
      intro i
      have := mul_le_mul_of_nonneg_left (g i) (p.nn i)
      have := congrArg (fun z => z*term α r i) k
      rw [show -(r^j*t)*(dterm α t i+D*term α r i)=
        -(r^j*(t*dterm α t i))-(t*r^j*D)*term α r i by grind,
        Semiring.mul_assoc (t^j) r, weightedMD,weightedMD]
      unfold term at *
      grind)
  have := congrArg (fun z => z*(U r).v) k
  have := congrArg (fun z => t^j*z) s
  apply (mul_le_mul_iff_of_pos_left (Moments.power_pos hr j)).mp
  grind

theorem Frame.elastic (p : Frame L ρ T φ) (hc : CompleteUnit R)
    (ht : 0<t) (q : t≤r) (h : φ r≤2) : φ t≤φ r := by
  have hr := lt_of_lt_of_le ht q
  by_cases e : L=0
  · rw [(p.point e t ht).1]; exact p.nonneg hc hr
  obtain ⟨_,_,d⟩ := regPair hc p.length p.density
  have y := Prism.elastic hc (d.sin.entire (endpoint p.length)) (p.sin hc p.density)
    ht q (p.nonneg hc hr) h (p.scale r hr)
  apply (mul_le_mul_iff_of_pos_right (p.sinPos hc (by have := p.length; grind) ht)).mp
  rw [←p.scale t ht]; exact y

#print axioms Frame.elastic

end Prism
