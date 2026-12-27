import PrismReal
import PrismLocal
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

variable {T T₁ T₂ : R → High.Block R} {φ φ₁ φ₂ : R → R}

variable (physical : Physical w₀ w₁ w₂ b c d e K m T T₁ T₂ φ φ₁ φ₂ U V P)
include physical

theorem Physical.low (hc : CompleteUnit R) (k : 1≤K) (ct : 32000*K*s=1) :
    LocalPath w₁ w₂ d e K b c s m := by
  intro r hr u
  have l := le_of_lt hr
  have y : 2*K*r≤1 := by
    have := mul_le_mul_of_nonneg_left u (show 0≤K by grind)
    grind
  have h := physical.solution.1
  obtain ⟨a,g,j,_⟩ := h.lengths
  have z := h.ceiling.1
  have Y := h.floor.1
  have x := offsetData (physical.offset hc Y) z l y
  have t := (physical.path.localData hc (le_refl _) z l y).2
  obtain ⟨i,w⟩ := physical.first.localData hc (by grind)
    (fun _ e => z _ ⟨e.1,by have := e.2; grind⟩) l y
  have v := (physical.second.localData hc (by grind)
    (fun _ e => z _ ⟨by have := e.1; grind,by have := e.2; grind⟩) l y).2
  rw [(combine hc j physical.first physical.second physical.path hr).2.2] at t
  exact ⟨P r,_,_,_,_,U r,V r,x,t,i,w,v,physical.behind.actual _ hr,physical.other.actual _ hr,
    (physical.jets _ hr).symm⟩

open Bridge DiskProof

omit physical in
def Detection [Euclidean R] (w₁ w₂ : R → R) (d e K Z A D : R)
    (m : Table R) (n : Nat) :=
  ∃ (a : R) (F : Map R) (k : Nat), ((k+13:Nat):R)≤A*D ∧
    ((Mode d (K⁻¹*a^2) w₁ ∧ Allowed d K k ∧ MainData m F K Z a A n k) ∨
      (Mode e (K⁻¹*a^2) w₂ ∧ Allowed e K k ∧ ∃ S, RemoteData m S F K Z a A e w₂ n k))

theorem Physical.long [Euclidean R] (hc : CompleteUnit R) (hk : 1≤K)
    (ha : 12800≤A) (hd : 1≤D) (v : Detection w₁ w₂ d e K Z A D m n) :
    Bridge.Long m n K Z A D := by
  obtain ⟨a,F,k,u,w⟩ := v
  have h : 32000*K*(32000*K)⁻¹=1 := Field.mul_inv_cancel (by grind)
  have c : Arbor.Channel w₁ w₂ b c d e K Z A D m n := ⟨_,a,F,k,h,physical.low hc hk h,u,w⟩
  exact (((physical.solution.1.slow hc c).reduce hc hk).slow ha).long hc hk ha hd

#print axioms Physical.long

end Prism
