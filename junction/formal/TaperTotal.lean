import TaperBeyond
import TaperMiddle
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge Moments
namespace Optical.Taper
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {r s t x y z a b c d e h u v w A B C D E H K L M X Y Z δ α β γ : R}
variable {j i n m k N : Nat} {f g q F G : R → R} {S : R → Prop} {p l τ : Nat → R}

open Short.Vol Short.RI Short.Taylor YLow
open Brouwer (Scalar)
variable {C₀ S₀ X₀ Y₀ : R → R → R}
variable {M₀ A₂ : R → R} {A₁ : (Nat → R) → R → R}
variable {P s₀ V A₀ : R → R} {ε : R}
variable {J₀ : Kernel (1:R)} {Jc : Kernel c}

variable {E₀ : R → R} {G₀ : Join.Grid E₀ n (t*α) d s L ε}
variable {P₀ T₀ V₀ W₀ : R → Jet R}

theorem exterior (path : Path b c J₀ Jc C₀ S₀ X₀ Y₀) (i : 0<b)
    (F₁ : Join.Family G₀ 1 X B K) (F₂ : Join.Family G₀ c⁻¹ Y B K)
    (q : Deck (2*n) (64*(t*α)) p)
    (z : Measured b c B C₀ S₀ Y₀ (F₁.Y p) (fun r => c*F₂.Y (fun _ => 0) r) M₀)
    (g : Growth n H s D d t h B) (j : 0<α) (u : α≤2) (v : ε≤t)
    (hr : 0<r) (o : Axis d y x) (eq : B*r=x^2-1)
    (bnd : x≤L) (beyond : 10000*(n:R)<d*x) : B<b*M₀ r := by
  have w:=le_of_lt hr
  obtain ⟨x₀,y₀⟩:=highRate g o.range eq beyond
  obtain ⟨C,_,s₁,v₁,a₁⟩:=pathEst path i w
  obtain ⟨l,k⟩:=guardOuter path.last o w eq bnd F₁ F₂ q g j u v
  have t₀ : 0≤charge t n := by have :=g.tp;have :=g.spend.1;unfold charge;grind
  apply exceeds t₀ g.spend.2 y₀ a₁ s₁ v₁ x₀ l k eq
  rw [z.clock _ w]
  have :=mul_nonneg (le_of_lt i) (show 0≤C₀ r 1-1 by grind)
  grind (ematch := 0)

theorem everyRate (hc : CompleteUnit R) (dp : 0<d) (bp : 0<B) (hr : 0<r)
    (en : B*t*d^2=1) : ∃ x y,Axis d y x ∧ B*r=x^2-1 ∧ r=rate t d y := by
  have p:=mul_pos bp hr
  obtain ⟨x,v,i⟩:=DiskProof.positiveRoot hc (show 0<B*r+1 by grind)
  have k : 1<x := by
    by_cases a : x≤1
    · have :=mul_le_mul_of_nonneg_left a (le_of_lt v);grind
    grind
  obtain ⟨y,o⟩:=axisExists dp k
  have s:=o.eq en
  exact ⟨x,y,o,by grind,le_antisymm ((mul_le_mul_iff_of_pos_left bp).mp (by grind))
    ((mul_le_mul_iff_of_pos_left bp).mp (by grind))⟩


theorem fullCurve (hc : CompleteUnit R) (path : Path b c J₀ Jc C₀ S₀ X₀ Y₀) (i : 0<b)
    (F₁ : Join.Family G₀ 1 X B K) (F₂ : Join.Family G₀ c⁻¹ Y B K)
    (q : Deck (2*n) (64*(t*α)) p)
    (z : Measured b c B C₀ S₀ Y₀ (F₁.Y p) (fun r => c*F₂.Y (fun _ => 0) r) M₀)
    (g : Growth n H s D d t h B) (j : 0<α) (u : α≤2) (v : ε≤t)
    (l : 1≤L) (e₀ : 1+24*B^2/b≤L^2)
    (nodes : Nodes (band d n) δ τ n)
    (main : Plateau b B d t n τ M₀) :
    ∀ r,0≤r → Floor b B M₀ r (Marks d t n τ r) := by
  intro r hr
  have h₁ : B<b*M₀ r ∨ B≤b*M₀ r ∧ Marks d t n τ r := by
    by_cases f : r=0
    · rw [f];exact Or.inl z.origin
    have k : 0<r:=by grind
    obtain ⟨x,y,o,eq,a₀⟩:=everyRate hc g.dp g.bp k g.energy
    by_cases m : L<x
    · exact Or.inl (far path z i k (tailLarge i g.bp k eq l e₀ m))
    by_cases b₀ : 10000*(n:R)<d*x
    · exact Or.inl (exterior path i F₁ F₂ q z g j u v k o eq (by grind) b₀)
    have s₀:=(o.bandIff (n:=n)).mpr (by grind)
    obtain ⟨k₀,r₀⟩:=main y s₀
    rw [a₀]
    by_cases t₀ : B=b*M₀ (rate t d y)
    · obtain ⟨i₀,l₀,h₀⟩:=r₀.mp t₀
      exact Or.inr ⟨k₀,i₀,l₀,by rw [h₀]⟩
    exact Or.inl (by grind)
  have h₂ : Marks d t n τ r → B=b*M₀ r := by
    rintro ⟨i,l,rfl⟩
    exact (main _ (nodes.inside i l).1).2.mpr ⟨i,l,rfl⟩
  rcases h₁ with m|⟨m,l⟩
  · exact ⟨le_of_lt m,fun _ => by grind,h₂⟩
  exact ⟨m,fun _ => l,h₂⟩

#print axioms fullCurve

end Optical.Taper
