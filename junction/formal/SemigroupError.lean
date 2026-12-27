import SemigroupFlow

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

theorem Shape.error (p : Shape c b d e U V J) (D₀ : Frame c b d e r W) :
    ∃ C,0<C ∧ ∀ B τ:R,0<B → 0<τ → 4*B*τ=C^2 → ∀ N : Ultra R,
    ∀ t:R,0≤t → ∀ h:R,Clock d r h → ∀ i:Nat,
    Close c b d e (tariff r C B τ h 0 ((i:R)*h) t)
      (D₀.seq U h i) (D₀.flow N t U) := by
  obtain ⟨C,o,s₀⟩ := p.steps D₀
  refine ⟨C,o,?_⟩
  intro B τ i j m N t t₀ h a n
  have l := (p.reg D₀.comp).1
  let x := (n:R)*h
  have y := tickLim D₀.comp N t₀
  have u := Lim.tiny N
  have v := (Lim.const N x).sub y
  have cost : Lim N (fun z => tariff r C B τ h z x ((tick z t:R)*z))
      (tariff r C B τ h 0 x t) :=
    ((Lim.const N τ).add ((Lim.const N B).mul
      (((v.mul v).add (Lim.const N (x*h))).add (y.mul u)))).add
      (((Lim.const N (r*C)).mul ((Lim.const N h).add u)).mul ((Lim.const N x).add y))
  apply limitClose (X₁:=fun _ => D₀.seq U h n) (Y₁:=fun z => D₀.seq U z (tick z t))
    (fun _ => Lim.const N _) (D₀.flowLim N t l) cost
  apply D₀.event
  intro z b
  exact cross (D₀.walk U l h a) (D₀.walk U l z b) a ⟨D₀.charge,o,i,j,m,a.pos,b.pos⟩
    (s₀ h a) (s₀ z b) (by rw [D₀.start,D₀.start]) n (tick z t)

theorem tariffBound (i : 0≤r) (j : 0<C) (a : 0<B) (g : 0<h) (l : h≤1)
    (_p : 0≤x) (w : x≤t) (y : t≤x+2*h) (m : t≤M) :
    tariff r C B τ h 0 x t ≤ τ+(B*(4+M)+2*r*C*M)*h := by
  have va := mul_nonneg (show 0≤t-x by grind) (show 0≤2*h-(t-x) by grind)
  have vb := mul_le_mul_of_nonneg_left (show t-x≤2*h by grind) (show 0≤2*h by grind)
  have vc := mul_le_mul_of_nonneg_left l (le_of_lt g)
  have vd := mul_le_mul_of_nonneg_right (le_trans w m) (le_of_lt g)
  have f : (x-t)*(x-t)+x*h+t*0≤(4+M)*h := by grind
  have := mul_le_mul_of_nonneg_left f (le_of_lt a)
  have := mul_le_mul_of_nonneg_left (show x+t≤2*M by grind)
    (mul_nonneg (mul_nonneg i (le_of_lt j)) (le_of_lt g))
  unfold tariff
  grind

def Uniform (D₀ : Frame c b d e r W) (U : Arbor.Tree R) :=
  ∀ M ε:R,0≤M → 0<ε → thin (fun h => Clock d r h ∧ ∀ (N:Ultra R) (t:R) (i:Nat),
    (i:R)*h≤t → t≤(i:R)*h+2*h → t≤M →
      Close c b d e ε (D₀.seq U h i) (D₀.flow N t U))

theorem Shape.uniform (p : Shape c b d e U V J) (D₀ : Frame c b d e r W) :
    Uniform D₀ U := by
  intro M ε a l
  obtain ⟨C,q,w⟩ := p.error D₀
  obtain ⟨τ,i,j⟩ := splitTol l (show (0:R)<2 by grind)
  obtain ⟨B,k,y⟩ := splitTol (show 0<C^2 by have := mul_pos q q;grind) (show 0<4*τ by grind)
  have e := w B τ k i (by grind)
  have v := D₀.charge
  have m := D₀.net.lengths.2.2.1
  let D := B*(4+M)+2*r*C*M
  have u : 0<D := by
    have := mul_pos k (show 0<4+M by grind)
    have := mul_nonneg (mul_nonneg v (le_of_lt q)) a
    unfold D;grind
  obtain ⟨δ,d₁,d₂⟩ := splitTol i u
  have ready : thin (Clock d r) := Clock.live D₀.comp m v (fun _ h => h)
  have sm : thin (fun h => h≤δ ∧ h≤1) := initial.pair _ _
    ⟨δ,d₁,fun _ _ h => h⟩ ⟨1,zero_lt_one,fun _ _ h => h⟩
  apply initial.enlarge _ _ (initial.pair _ _ ready sm)
  intro h s₀
  obtain ⟨c₀,x,z⟩ := s₀
  refine ⟨c₀,?_⟩
  intro N t n f g h₁
  have b := timeNN c₀.pos n
  apply (e N t (le_trans b f) h c₀ n).weaken
  apply le_trans (tariffBound v q k c₀.pos z b f g h₁)
  change τ+D*h≤ε
  have := mul_le_mul_of_nonneg_left x (le_of_lt u)
  grind

end Stopped
