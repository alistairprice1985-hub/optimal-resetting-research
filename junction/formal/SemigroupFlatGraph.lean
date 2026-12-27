import SemigroupShiftGraph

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

namespace Feller
open Semigroup (curve flatConstant)
variable (p:Feller c b d e r W S₁) (q:Feller c b d e r W S₂) (hc:CompleteUnit R)
include p q
theorem regularCurve (i : CGraph c b d e U) (j : 0≤a) (g : a≤t) (l : 0<ε) :
    ∃ δ:R,0<δ ∧ ∀ z:R, 0≤z → z≤t → a-δ≤z → z≤a+δ →
      Close c b d e ε (curve S₁ S₂ t U a) (curve S₁ S₂ t U z) := by
  obtain ⟨η,m,k⟩ := splitTol l (show (0:R)<2 by grind (ematch:=0))
  have z := le_trans j g
  have y := q.preserves (t-a) (by grind (ematch:=0)) U i
  obtain ⟨δ,d₁,u⟩ := p.continuous _ y t η z m
  obtain ⟨τ,w₁,v⟩ := q.continuous _ i t η z m
  obtain ⟨e₁,x,o,f⟩ := smaller d₁ w₁
  refine ⟨e₁,x,?_⟩
  intro b₀ n₀ t₀ a₁ a₂
  have m₀ : Close c b d e η (S₁ a (S₂ (t-a) U)) (S₁ b₀ (S₂ (t-a) U)) := by
    rcases (show a≤b₀ ∨ b₀≤a from le_total) with h|h
    · exact u _ _ j h t₀ (by grind (ematch:=0))
    exact (u _ _ n₀ h g (by grind (ematch:=0))).flip
  have m₁ : Close c b d e η (S₂ (t-a) U) (S₂ (t-b₀) U) := by
    rcases (show a≤b₀ ∨ b₀≤a from le_total) with h|h
    · exact (v (t-b₀) (t-a) (by grind (ematch:=0)) (by grind (ematch:=0)) (by grind (ematch:=0)) (by grind (ematch:=0))).flip
    exact v (t-a) (t-b₀) (by grind (ematch:=0)) (by grind (ematch:=0)) (by grind (ematch:=0)) (by grind (ematch:=0))
  have m₂ := p.contract _ n₀ _ _ y (q.preserves (t-b₀) (by grind (ematch:=0)) U i) _ m₁
  exact (m₀.chain m₂).weaken (by grind (ematch:=0))

theorem flat (i : CGraph c b d e U) (j : CGraph c b d e V)
    (a₀ : GenAtZero c b d e S₂ U V) (z : 0≤a) (g : a≤t) (l : 0<ε) :
    thin (fun h => a+h≤t →
      Close c b d e (h*ε) (curve S₁ S₂ t U a) (curve S₁ S₂ t U (a+h))) := by
  obtain ⟨η,m,k⟩ := splitTol l (show (0:R)<3 by grind)
  obtain ⟨δ,w,x⟩ := regularCurve p q j z g m
  have a₁ : 0≤t-a := by grind
  have u := q.preserves (t-a) a₁ _ i
  have v := q.preserves (t-a) a₁ _ j
  have s₀ := p.shift u v (q.transfer p u v (q.actsAt i j a₀ a₁)) m
  have t₀ := q.shift i j a₀ m
  have e₀ : thin (fun h:R => 0<h ∧ h≤δ) := ⟨δ,w,fun _ y o => ⟨y,o⟩⟩
  apply initial.enlarge _ _ (initial.pair _ _ (initial.pair _ _ s₀ t₀) e₀)
  rintro h ⟨⟨y,f⟩,o,d₀⟩ n
  have z₀ : 0≤a+h := by grind
  have hp : 0≤t-(a+h) := by grind
  have d₁ := x (a+h) z₀ n (by grind) (by grind)
  have d₂ := y a z
  have d₃ := f _ hp
  rw [show t-(a+h)+h=t-a by grind] at d₃
  have u₁ := q.preserves _ hp _ i
  have v₁ := q.preserves _ hp _ j
  have d₄ := p.contract _ z₀ _ _ u (u₁.affine v₁ h) _ d₃
  intro a₂
  have eq₁ := d₁ a₂
  have eq₂ := d₂ a₂
  have eq₃ := d₄ a₂
  rw [p.linear _ z₀ _ _ u₁ v₁ h a₂,a₂.mixAt] at eq₃
  rw [a₂.mixAt] at eq₂
  unfold curve at eq₁ ⊢
  have := mul_le_mul_of_nonneg_left eq₁.1 (le_of_lt o)
  have := mul_le_mul_of_nonneg_left eq₁.2 (le_of_lt o)
  have := congrArg (fun z => h*z) k
  grind (ematch:=0)

include hc
theorem agreeAt (i : CGraph c b d e U) (j : CGraph c b d e V)
    (a₀ : GenAtZero c b d e S₂ U V) (l : 0≤t) : Same c b d e (S₁ t U) (S₂ t U) := by
  have z := flatConstant (A₁:=curve S₁ S₂ t U) hc l
    (fun _ x y _ v => regularCurve p q i x y v)
    (fun _ x y _ v => flat p q i j a₀ x y v)
  intro o
  have h := z o
  unfold curve at h
  rw [show t-0=t by grind (ematch:=0),show t-t=0 by grind (ematch:=0),p.identity _ (q.preserves _ l _ i) o] at h
  have d := q.preserves _ (le_refl 0) _ i
  have a := p.contract _ l _ _ d i 0
    (by intro x; rw [q.identity _ i x];grind (ematch:=0)) o
  grind (ematch:=0)

theorem agreeImage (i : CGraph c b d e U) (j : CGraph c b d e V)
    (a₀ : GenAtZero c b d e S₂ U V) (l : 0≤t) : Same c b d e (S₁ t V) (S₂ t V) := by
  apply equality
  intro ε w
  obtain ⟨δ,d₁,d₂⟩ := splitTol w (show (0:R)<2 by grind)
  obtain ⟨h,x,k⟩ := initial.pair _ _ (p.shift i j (q.transfer p i j a₀) d₁) (q.shift i j a₀ d₁)
  obtain ⟨y,z⟩ := k h x (le_refl _)
  intro o
  have u := y t l o
  have v := z t l o
  rw [o.mixAt,agreeAt p q hc i j a₀ l o,
    agreeAt p q hc i j a₀ (show 0≤t+h by grind) o] at u
  rw [o.mixAt] at v
  have := congrArg (fun q => h*q) d₂
  constructor
  · apply (mul_le_mul_iff_of_pos_left x).mp;grind (ematch:=0)
  apply (mul_le_mul_iff_of_pos_left x).mp;grind (ematch:=0)


end Feller
#print axioms Feller.agreeImage
end Stopped

