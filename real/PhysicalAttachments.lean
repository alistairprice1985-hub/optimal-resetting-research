import PhysicalOrder
import PhysicalMatched

noncomputable section
namespace RealRestart
open Optical.Taper
variable {K u L₁ L₂ x y t : ℝ} {k : ℕ}

/-- For every count in the lower range, including one, a single interval
    and level work for any distinct list, with smooth unit collars or
    arbitrary finite orders of polynomial agreement at the attachments. -/
def Attached (K L₁ L₂:ℝ) :=
  ∃M:ℕ,1≤M ∧ Phi K L₁ L₂≤10^23*(M:ℝ) ∧
    ∀m:ℕ,1≤m → m≤M → MatchedRange K L₁ L₂ (min 1 (min L₁ L₂)/2) m

theorem attachedRange (kp:1≤K) (l:0<L₁) (r:0<L₂) (big:10^41≤Phi K L₁ L₂) :
    Attached K L₁ L₂:=by
  obtain ⟨u,k,i,_,_⟩:=polynomialOrder kp l r
  have a:=(scorePhi kp i).2.2
  have b:=pow_le_pow_left₀ (by positivity) big 4
  obtain ⟨M,v,z,h⟩:=Boundary.allCounts complete kp i (by linarith)
  refine ⟨M,v,?_,?_⟩
  · apply unquartic (by positivity)
    rw [mul_pow]
    linarith [show (0:ℝ)≤(M:ℝ)^4 by positivity]
  rw [←junctionOfIndex i]
  exact fun m h₁ h₂=>matchedRange (half_pos i.pos) h₁ (h m h₁ h₂)

/-- Order bounds for the full class plus the explicit stronger construction. -/
theorem attachmentOrder (kp:1≤K) (l:0<L₁) (r:0<L₂) :
    Growth K L₁ L₂ (fun d e=>d=L₁ ∧ e=L₂) ∧
    Growth K L₁ L₂ (fun d e=>d≤L₁ ∧ e≤L₂) ∧
    (10^41≤Phi K L₁ L₂ → Attached K L₁ L₂) :=
  ⟨(physicalOrder kp l r).1,(physicalOrder kp l r).2,attachedRange kp l r⟩

#print axioms attachedRange
#print axioms attachmentOrder
end RealRestart
