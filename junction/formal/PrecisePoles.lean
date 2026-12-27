import PreciseCross
import HorizonCompact
import HorizonMesh
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Moments Short.Vol Short.RI Arbor Bridge
namespace Prism.Precision
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D M L X Y H₀ δ ε ρ u α : R} {n k p i j N m : Nat}
variable {β μ ω τ l : Nat → R} {F H J : Table R}
open Witness (Abs)
open Backdrop (chunk single)
open Horizon

open YLow (Jet)
variable {w₀ w₁ w₂ : R → R}
variable {U V P : R → Jet R} {T T₁ T₂ : R → High.Block R}
variable {φ φ₁ φ₂ : R → R}
variable (model:Physical w₀ w₁ w₂ b c d e K F T T₁ T₂ φ φ₁ φ₂ U V P)

variable [Euclidean R]
include model

theorem cleared (hc:CompleteUnit R) (hk:1≤K) (hr:0<r)
    (eq:2*(φ₁ r+φ₂ r)=3) (hp:0<δ) (q:32*δ≤K*r)
    (cut:1024000*s=1) (seg:Backdrop.Pool μ ω s K U ∨ Backdrop.Pool μ ω s K V)
    (y:Trunc μ t N) (e:t^2=400*δ) :
    ∃m:Nat, m≤11*N+72 ∧ Sheet (Witness.segment K F) δ
      (2^(100*N+723)*F 0 (K⁻¹*(32*δ))) m := by
  obtain ⟨p₀,s₀,v₀,w₀,b₁,b₂,b₃,b₄,pp,sp,vp,wp,_,l₁,l₂⟩ := model.skyline hc hk hr eq hp q
  have sm : ∀ i,i<N → μ i≤400*δ := by rw [←e]; exact y.low
  have lg : ∀ i,N≤i → 400*δ<μ i := by rw [←e]; exact y.high
  have hs : 0≤s := by grind
  have pk : 0<K := by grind
  rcases seg with x|x
  · obtain ⟨_,_,w⟩ := Backdrop.pool hc hk cut model.other
    exact condense hc hs pk hp x w sm lg b₁ b₂ b₃ b₄ pp sp vp wp l₁
  obtain ⟨_,_,w⟩ := Backdrop.pool hc hk cut model.behind
  exact condense hc hs pk hp x w sm lg b₁ b₃ b₂ b₄ pp vp sp wp l₂

theorem lowFromPoles (hc:CompleteUnit R) (hk:1≤K) (hr:0<r)
    (eq:2*(φ₁ r+φ₂ r)=3) (hp:0<δ) (q:32*δ≤K*r)
    (cut:1024000*s=1) (seg:Backdrop.Pool μ ω s K U ∨ Backdrop.Pool μ ω s K V)
    (y:Trunc μ t N) (e:t^2=400*δ) (lad:∀n,Ladder F n)
    (a:Contacts (Witness.segment K F) M δ (k+1) τ)
    (l:0<M) (h:1≤2^p*ε) (gap:(1+ε)*M≤Witness.segment K F 0 δ) :
    k≤100*N+p+862 := by
  obtain ⟨m,u,z⟩:=cleared model hc hk hr eq hp q cut seg y e
  by_cases v:m<k
  · have f:=estimate z hc hp (Witness.segmentLadder hk (lad _)) (z.nn hp) v a
    have g:=countLevel l h gap (grow32 model hc hr eq (by grind) hp q) f
    omega
  omega
#print axioms lowFromPoles

end Prism.Precision
