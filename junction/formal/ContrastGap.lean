import ContrastSample
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Short.Taylor Moments
namespace Contrast
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v w A B C H K L M N P Q S T V W X Y Z δ α β γ ε ρ σ p q : R}
variable {E f g : R → R} {j k i n : Nat} {F G U V₀ : Nat → R} {m : Nat → R → R}
open YLow Short.RI Short.Vol Prism.JunctionLink
variable {w₀ w₁ w₂:R → R} {hc:CompleteUnit R} {M₀: R → Jet R}
open Correct
variable {X₀ Y₀:Nat → R → R} {U₀ V₁:Nat → Nat → R → R}

def UpperRate (hc:CompleteUnit R) :=
  ∀ {b c x y K:R} {w₀ w₁ w₂:R → R} (g:Arbor.Medium w₀ w₁ w₂ b c x y K) {m:Nat → R → R},
  Ident m (g.meanTable hc 0) → ∀ r,0≤r → m 1 r=0 → r≤384

def Region (hc:CompleteUnit R) (K L:R) :=
  ∀ {b c x y:R} {w₀ w₁ w₂:R → R} (g:Arbor.Medium w₀ w₁ w₂ b c x y K) {m:Nat → R → R},
  Ident m (g.meanTable hc 0) → x≤L → y≤L → ArmAbs.Report m 2

theorem compactGap (hc:CompleteUnit R) (e:Switch.BM.Exponential E) (u:UpperRate hc)
    (l:0<L) : ∃ K:R,1<K ∧ Region hc K L := by
  apply Classical.byContradiction
  intro d
  obtain ⟨f,p,q⟩ := tiny hc
  let J := fun i=>1+f i
  have h (i:Nat) : Nonempty (Sample hc (J i) L) := by
    apply Classical.byContradiction
    intro v
    apply d
    refine ⟨J i,by unfold J;have := p i;grind,?_⟩
    intro b c x y w₀ w₁ w₂ g m a b₁ b₂
    apply Classical.byContradiction
    intro r
    obtain ⟨_,_,_,_,_,_,t⟩ := failure hc a.1 r (u g a)
    exact v ⟨⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,g,b₁,b₂,a,t⟩⟩
  let s := fun i=>Classical.choice (h i)
  obtain ⟨σ,A,t,v⟩ := select hc (fun j i=>(s i).vec j) 10 (show 0<384+L by grind)
    (fun j i _=>(s i).bounded j)
  have k : Lim J 1 := ((Lim.const 1).add q).congr (fun i=>rfl) (by grind)
  exact Sample.impossible hc e (k.pick t) (fun i=>s (σ i)) A v

#print axioms compactGap
end Contrast
