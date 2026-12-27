import SemigroupUniqueness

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

variable {S₁:R → Arbor.Tree R → Arbor.Tree R}

theorem ramp (hc : CompleteUnit R) (cp : 0<c) :
    ∃ U:Arbor.Tree R, C₀ c b d e U ∧ Each c b d e U ∧ BelowG c b d e U (unit R) ∧
    U.back 0=1 := by
  let U : Arbor.Tree R := ⟨fun x => c⁻¹*x, fun _ => 1, fun _ => 1, fun _ => 1⟩
  have z := Field.inv_mul_cancel (a:=c) (by grind)
  have i := le_of_lt (inv_pos_iff.mpr cp)
  refine ⟨U,⟨prCont hc ((Pr.ident hc).scale hc c⁻¹),prCont hc (Pr.const hc 1),
    prCont hc (Pr.const hc 1),prCont hc (Pr.const hc 1),?_,⟨z,z⟩,rfl⟩,?_,?_,rfl⟩
  · dsimp only [U];grind
  · exact ⟨fun x h => mul_nonneg i h.1,fun _ _ => zero_le_one,
      fun _ _ => zero_le_one,fun _ _ => zero_le_one⟩
  intro o
  rw [o.oneGet]
  cases o with
  | trunk x p => exact le_trans (mul_le_mul_of_nonneg_left p.2 i) (by rw [z];exact le_refl _)
  | _ => exact le_refl _

open Classical in
noncomputable def tail (T:R → Arbor.Tree R → Arbor.Tree R) (t:R) :=
  if 0<t then (T t (unit R)).back 0 else 1

namespace Killed
variable (p : Killed c b d e r W S₁)
include p
theorem away (dc:0≤d) (l : 0<t) (j : 0<ε) :
    ∃ δ:R,0<δ ∧ ∀ y:R,0≤y → t-δ≤y → y≤t+δ →
      -ε≤tail S₁ y-tail S₁ t ∧ tail S₁ y-tail S₁ t≤ε := by
  obtain ⟨a,g,k⟩ := splitTol l (show (0:R)<2 by grind)
  obtain ⟨h,o,w⟩ := p.continuous _ (p.regular a g) t ε (le_of_lt l) j
  obtain ⟨δ,d₁,v,b₁⟩ := smaller o g
  refine ⟨δ,d₁,?_⟩
  intro y _ x z
  have yp : 0<y := by grind
  have mp : 0≤y-a := by grind
  have tp : 0≤a := le_of_lt g
  let q : Spot c b d e := .back 0 ⟨le_refl _,dc⟩
  have eq (s:R) (i:0≤s) (f : 0<a+s) :
      tail S₁ (a+s)=q.get (S₁ s (S₁ a (unit R))) := by
    rw [tail,if_pos f]
    exact p.propagate a s g i q
  have eq₁ := eq (y-a) mp (by grind)
  have eq₂ := eq a tp (by grind)
  rw [show a+(y-a)=y by grind] at eq₁
  rw [show a+a=t by grind] at eq₂
  rw [eq₁,eq₂]
  rcases (show y-a≤a ∨ a≤y-a from le_total) with i|i
  · exact w (y-a) a mp i (by grind) (by grind) q
  exact (w a (y-a) tp i (by grind) (by grind)).flip q

theorem atZero (hc : CompleteUnit R) (nw : Network c b d e W) (cp : 0<c)
    (j : 0<ε) :
    ∃ δ:R,0<δ ∧ ∀ y:R,0≤y → y≤δ → -ε≤tail S₁ y-1 ∧ tail S₁ y-1≤ε := by
  obtain ⟨U,i,u,v,w⟩ := ramp (b:=b) (d:=d) (e:=e) hc cp
  obtain ⟨h,x,k⟩ := p.continuous U i 1 ε zero_le_one j
  obtain ⟨δ,d₁,g,z⟩ := smaller x (zero_lt_one (R:=R))
  refine ⟨δ,d₁,?_⟩
  intro y a l
  unfold tail
  split
  next yy =>
    let q : Spot c b d e := .back 0 ⟨le_refl _,nw.lengths.2.2.1⟩
    have m := (p.mass y yy q _).mp (le_refl _) U i u v
    have y₀ := k 0 y (le_refl _) a (by grind) (by grind) q
    rw [p.identity U i q,show q.get U=1 from w] at y₀
    have up := (p.bounded y a _ (unitReg _ _ _ _) _ zero_le_one (sizeUnit _ _ _ _)).atSpot q
    change -ε≤q.get (S₁ y (unit R))-1 ∧ q.get (S₁ y (unit R))-1≤ε
    grind (ematch:=0)
  next => grind

theorem tailContinuous (hc : CompleteUnit R) (nw : Network c b d e W) (cp : 0<c) (L:R) :
    EdgeC L (tail S₁) := by
  intro t l ε i
  by_cases x : 0<t
  · obtain ⟨δ,j,k⟩ := p.away nw.lengths.2.2.1 x i
    exact ⟨δ,j,fun y g => k y g.1⟩
  obtain ⟨δ,j,k⟩ := p.atZero hc nw cp i
  have a := l.1
  refine ⟨δ,j,?_⟩
  intro y g _ z
  rw [show tail S₁ t=1 by rw [tail,if_neg x]]
  exact k _ g.1 (by grind)

end Killed
end Stopped
