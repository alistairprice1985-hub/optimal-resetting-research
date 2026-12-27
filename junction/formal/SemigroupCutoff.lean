import SemigroupGeometric

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace Stopped
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e r s t u v x y z h l B C D X Y K L M α β γ δ ε η τ : R} {i j k n m : Nat}
variable {f g F G S : R → R}
open Short.Vol Short.RI Arbor
variable {W U V H J T Z A A₀ A₁ X₀ X₁ : Arbor.Tree R}
variable {P Q : Nat → Arbor.Tree R}
variable {ρ : R → R} {N : Ultra R}
variable {D₀ : Frame c b d e r W}

variable {S₁ S₂:R → Arbor.Tree R → Arbor.Tree R} {o:Spot c b d e}

def Spot.active (o:Spot c b d e) := match o with
  | .trunk x _ => 0<x
  | _ => True

theorem Spot.dead (z:¬o.active) (w:C₀ c b d e U) : o.get U=0 := by
  cases o with
  | trunk x h =>
    change ¬0<x at z
    change U.trunk x=0
    rw [show x=0 by have:=h.1;grind,w.tip]
  | _ => exact False.elim (z trivial)

open Classical in
noncomputable def capOne (f:R → R) (x:R) : R := if f x≤1 then f x else 1

theorem EdgeC.cap (p:EdgeC L f) : EdgeC L (capOne f) := by
  intro x w ε u
  obtain ⟨δ,j,k⟩:=p x w ε u
  refine ⟨δ,j,?_⟩
  intro y v a b₀
  have :=k y v a b₀
  unfold capOne
  split <;>split <;>grind

theorem Spot.ramp (hc:CompleteUnit R) (cp:0<c) (p:o.active) :
    ∃ U:Arbor.Tree R, C₀ c b d e U ∧ Each c b d e U ∧ BelowG c b d e U (unit R) ∧
    o.get U=1 := by
  have v : ∃ x:R,0<x ∧ x≤c ∧ ∀ (z:R) (w:Inside c z),o=Spot.trunk z w → x=z := by
    cases o with
    | trunk z w =>
      exact ⟨z,p,w.2,fun _ _ h=>by cases h;rfl⟩
    | _ => exact ⟨c,cp,le_refl _,fun _ _ h=>by cases h⟩
  obtain ⟨x,k,h,t⟩:=v
  let U : Arbor.Tree R := ⟨capOne (fun y=>x⁻¹*y),fun _=>1,fun _=>1,fun _=>1⟩
  have y:=le_of_lt (inv_pos_iff.mpr k)
  have z:=Field.inv_mul_cancel (a:=x) (by grind)
  have a : ∀ l,x≤l → U.trunk l=1 := by
    intro l m
    have :=mul_le_mul_of_nonneg_left m y
    dsimp only [U,capOne]
    split <;>grind
  refine ⟨U,⟨(prCont hc ((Pr.ident hc).scale hc x⁻¹)).cap,
    prCont hc (Pr.const hc 1),prCont hc (Pr.const hc 1),prCont hc (Pr.const hc 1),
    ?_,⟨a c h,a c h⟩,rfl⟩,?_,?_,?_⟩
  · dsimp only [U,capOne]
    split <;>grind
  · refine ⟨?_,fun _ _=>zero_le_one,fun _ _=>zero_le_one,fun _ _=>zero_le_one⟩
    intro r l
    have :=mul_nonneg y l.1
    dsimp only [U,capOne]
    split <;>grind
  · intro o
    rw [o.oneGet]
    cases o with
    | trunk x p =>
      dsimp only [Spot.get,U,capOne]
      split <;>grind
    | _ => exact le_refl _
  cases o with
  | trunk l m => exact a l (by rw [t l m rfl];exact le_refl _)
  | _ => rfl

open Classical in
/-- Survival probability, with immediate absorption for an initial
    position at the target. -/
noncomputable def life (T:R → Arbor.Tree R → Arbor.Tree R) (o:Spot c b d e) (t:R) :=
  if o.active then point T o (unit R) t else 0

theorem Killed.lifePositiveTime (p:Killed c b d e r W S₁)
    (o:Spot c b d e) (j:0<t) : life S₁ o t=o.get (S₁ t (unit R)) := by
  unfold life
  split
  next => exact pointPos _ _ _ j
  next h => exact (Spot.dead h (p.regular _ j)).symm

end Stopped

