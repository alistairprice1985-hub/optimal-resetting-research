import PhysicalOrder
import SemigroupProcessReal

noncomputable section
namespace RealRestart
open Optical.Taper
variable {K u L₁ L₂ x y t : ℝ} {k : ℕ}

open Arbor Prism.JunctionLink Transition Stopped

/-- Hitting-time interpretation for every medium and every rate
    used in the extrema, including r = 0. -/
def FirstVisitMeans {w v z:ℝ→ℝ} {b c:ℝ}
    (g:Medium w v z b c L₁ L₂ K) (f:ℝ→ℝ):Prop:=
  ∀r:ℝ,0≤r → ∃T U κ,
    TreeLaw (lengths g) r (oriented b c w v z) T U κ ∧
      Model κ (target (lengths g)) (start (lengths g)) (tail T) (f r)

theorem realization {w v z:ℝ→ℝ} {b c:ℝ} (g:Medium w v z b c L₁ L₂ K) :
    FirstVisitMeans g (physicalMean g complete) := by
  obtain ⟨_,T,U,κ,h⟩:=processes g
  intro r i
  exact ⟨T r,U r,κ r,(h r i).1,(h r i).2.2.2⟩

theorem searchOnTree (kp:1≤K) (l:0<L₁) (r:0<L₂) :
    (∀ (w v z:ℝ→ℝ) (b c d e:ℝ) (g:Medium w v z b c d e K),
      FirstVisitMeans g (physicalMean g complete)) ∧
    Growth K L₁ L₂ (fun d e=>d=L₁ ∧ e=L₂) ∧
    Growth K L₁ L₂ (fun d e=>d≤L₁ ∧ e≤L₂) ∧
    (10^41≤Phi K L₁ L₂ →
      ∃M:ℕ,1≤M ∧ Phi K L₁ L₂≤10^23*(M:ℝ) ∧
        ∀m:ℕ,1≤m → m≤M →
        Prescribe K L₁ L₂ (min 1 (min L₁ L₂)/2) m ∧
        Separate K L₁ L₂ (min 1 (min L₁ L₂)/2) m):=by
  obtain ⟨a,h⟩:=physicalOrder kp l r
  exact ⟨fun _ _ _ _ _ _ _ g=>realization g,a,h,prescriptionRange kp l r⟩

#print axioms searchOnTree
end RealRestart
