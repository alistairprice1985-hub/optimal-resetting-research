import FineMaximum
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

noncomputable section
namespace RealRestart.Launch
open Prism.JunctionLink Arbor Set
variable {b c d e r t K L₁ L₂ x y q ε : ℝ} {n k : ℕ}
variable {w v z f h : ℝ→ℝ}
set_option maxHeartbeats 1600000

open Filter Topology Spacing
/-- An observable involving only the physically meaningful half-line. -/
def Relevant (P:(ℝ→ℝ)→ℕ→Prop):Prop:=
  ∀{f h:ℝ→ℝ}, EqOn f h (Ici 0) → ∀ n, P f n → P h n

theorem globalRates : Relevant GlobalRates:=by
  rintro f h a n ⟨s,u,v,j⟩
  refine ⟨s,u,v,?_⟩
  intro x i
  obtain ⟨p,m⟩:=j x i
  refine ⟨p,?_⟩
  rw [isMinOn_iff] at m ⊢
  intro y t
  rw [←a p,←a t]
  exact m y t

theorem localRates : Relevant LocalRates:=by
  rintro f h a n ⟨s,u,v,j⟩
  refine ⟨s,u,v,?_⟩
  intro x i
  obtain ⟨p,m⟩:=j x i
  have e:f =ᶠ[𝓝[Ici 0] x] h:=eventuallyEq_of_mem self_mem_nhdsWithin a
  exact ⟨p,m.congr e p⟩

theorem stationaryRates : Relevant CriticalRates:=by
  rintro f h a n ⟨s,p,l,t⟩
  refine ⟨s,p,l,?_⟩
  intro i j ij jk x
  have e:f =ᶠ[𝓝 (s i)] h:=eventuallyEq_of_mem (Ici_mem_nhds (p i (ij.trans_lt jk))) a
  rw [←e.iteratedDeriv_eq]
  exact t _ _ ij jk x

theorem weakRates (q:ℝ) : Relevant (Achieves q):=by
  rintro f h a n ⟨M,s,p,u,l,t⟩
  refine ⟨M,s,fun r i=>(p r i).trans_eq (a i),fun r i=>(u r i).trans_eq (a i.le),?_,?_⟩
  · intro i w
    obtain ⟨y,z⟩:=l _ w
    exact ⟨y,(a y).symm.trans z⟩
  intro i w
  obtain ⟨r,y,z,b⟩:=t _ w
  have v:0≤r:=le_trans (l i (by omega)).1 y.le
  exact ⟨r,y,z,b.trans_eq (a v)⟩

theorem strictRates (q:ℝ) : Relevant (fun f n=>Robust.Selected n q f):=by
  intro f h a n p
  letI : Bridge.Euclidean ℝ:=Classical.choice (Bridge.metric complete)
  exact Optical.Taper.Fine.carry p (fun _ i=>a i)
#print axioms globalRates
#print axioms localRates
#print axioms stationaryRates
#print axioms weakRates
#print axioms strictRates

end RealRestart.Launch
