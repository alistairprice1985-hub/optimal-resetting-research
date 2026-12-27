import FarArmOrder
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Moments
namespace FarArm
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e h i j k l p q r s t u v x y z A B C D H K L M N P Q T W X Y Z δ ε μ : R}
variable {i₀ j₀ n : Nat} {f g F G E U V W₀ w₀ w₁ w₂ : R → R}
open Arbor Short.RI Short.Vol
variable {W₁ W₂ U₁ U₂ V₁ V₂ : Arbor.Tree R}
variable {F₁ F₂ : R → R}

theorem bounds (m : Medium w₀ w₁ w₂ b c d e K)
    (i : 0<r) (j : r*K≤s) :
    listed c b d e r r (unit R) (oriented b c w₀ w₁ w₂) ∧
    listed c b d e r s (oriented b c w₀ w₁ w₂) (unit R) := by
  obtain ⟨u,v,w⟩:=m.floor
  obtain ⟨u',v',w'⟩:=m.ceiling
  obtain ⟨l,p,q,_,_⟩:=m.lengths
  have y:=graph u l p q v w m.lengths.2.2.2.1 m.lengths.2.2.2.2
  have low {L : R} {f : R→R} (z : Density L f) : lePot L r r (fun _=>1) f:=
    fun x a=>mul_le_mul_of_nonneg_left (z.floor x a) (le_of_lt i)
  have hi {L : R} {f : R→R} (z : ∀ x,Inside L x → f x≤K) : lePot L r s f (fun _=>1):=by
    intro x a;rw [Semiring.mul_one]
    exact le_trans (mul_le_mul_of_nonneg_left (z x a) (le_of_lt i)) j
  refine ⟨⟨low y.trunk,low y.bridge,low y.back,low y.side⟩,hi ?_,hi ?_,hi v',hi w'⟩
  · rintro x ⟨_,_⟩;exact u' _ ⟨by grind,by grind⟩
  rintro x ⟨_,_⟩;exact u' _ ⟨by grind,by grind⟩

def UnitRelation (E : R→R) (p d e z y : R) :=
  Clear.top E z (d+e) (d-e) p*(1-y)=Clear.bot E z (d+e) (d-e) ∧ 0≤y ∧ y≤1

theorem flat (hc : CompleteUnit R) (e₀ : Switch.BM.Exponential E)
    (n : Network c b d e (unit R)) (p : Family c b d e (unit R)) (j : b+c=1) (i : 0<z) :
    UnitRelation E (2*b-1) d e z (z^2*p.moment 0 (z^2)) := by
  have s : 0<z^2:=by have :=mul_pos i i;grind
  have t:=n.lengths.2.2.1
  have y : 0≤p.moment 0 (z^2):=((p.series _ s).nn hc s 1).2.2.1 0 ⟨le_refl _,t⟩
  have u : 0≤1-z^2*p.moment 0 (z^2):=BarrierCap.hitNN hc t p 0 s
  exact ⟨known hc e₀ n p j i,mul_nonneg (le_of_lt s) y,by grind⟩
#print axioms flat

end FarArm

