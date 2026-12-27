import SoftBarrierSmall
import SmallBarrierReal
import PhysicalCut
import SearchProcesses

noncomputable section
namespace RealRestart
open Optical.Taper Prism.JunctionLink Arbor Short.RI

/-- Both reflecting arms restrict the same smooth profile. The path has
density one, as do both arms on a neighborhood of the attachment. The
selected minimizers may include zero and all separators are strict. -/
def SmoothBarrier (d e K q : ℝ) (k : ℕ) :=
  let b := min 1 (min d e)/2
  ∃ w, UnitNearVertex w ∧ ∃ g : Medium flat w w b (1-b) d e K,
    Robust.Selected k q (physicalMean g complete) ∧
    (∃ s : ℕ → ℝ, BarrierCap.Listed (physicalMean g complete)
      (physicalMean g complete (s 0)) q k s) ∧
    FirstVisitMeans g (physicalMean g complete) ∧
    ∃ Q : ℝ → ℝ → Occ.Obs ℝ → ℝ, ∀ r, 0≤r →
      Stopped.PositiveLaw flat w w b (1-b) d e r (Q r) ∧
      Occ.Expected (Q r) (physicalMean g complete r)

variable {b c d e K q ε : ℝ} {j n k : ℕ} {w : ℝ → ℝ}

theorem SmoothBarrier.realizes (h : SmoothBarrier d e K q k) :
    BarrierLink.Realizes complete d e K q k := by
  obtain ⟨w,_,g,s,l,_,t⟩ := h
  exact ⟨_,_,w,g,_,RealRestart.canonical g,s,l,t⟩

theorem softBarrierAt (a : 2*b=min 1 (min d e)) (l : b+c=1) (t : 1≤k)
    (u : SoftBarrier.Valid smoothForm w) (g : Medium (fun _ => 1) w w b c d e K)
    (p : Robust.Selected k q (physicalMean g complete)) : SmoothBarrier d e K q k := by
  have x : b=min 1 (min d e)/2 := by linarith
  have y : c=1-min 1 (min d e)/2 := by linarith
  subst b
  subst c
  have v : UnitNearVertex w := by
    rcases u with rfl | h
    · exact ⟨contDiff_const,1,zero_lt_one,fun _ _ => rfl⟩
    exact nearVertex h
  exact ⟨w,v,g,p,BarrierLink.accepts p t,realization g,(stopped g).2⟩

theorem softSelection (d e : ℝ) :
    min 1 (min d e)=1 ∨ min 1 (min d e)=d ∨ min 1 (min d e)=e := by
  rcases min_choice (1:ℝ) (min d e) with a|a
  · exact Or.inl a
  rw [a]
  exact Or.inr (min_choice d e)

/-- Same brackets, upper count and lower constant as smallBarrier, with
a smooth witness equal to one on collars of both attachments. -/
theorem smallBarrierSmooth (pd : 0<d) (pe : 0<e) (kp : 1≤K)
    (p : 0<ε) (u : ε≤1) (band : 1≤K*(min 1 (min d e))^2*ε^10) :
    ∃ j n:ℕ, (2:ℝ)^j≤K*(min 1 (min d e))^2 ∧ K*(min 1 (min d e))^2≤2^(j+1) ∧
      ε*(2:ℝ)^n≤1 ∧ 1≤ε*2^(n+1) ∧
      BarrierLink.UpperCount complete d e K (1+ε) (502*((j+1)*(n+1))) ∧
      ∃ k:ℕ,1≤k ∧ (j+1)*(n+1)≤8388608*k ∧ SmoothBarrier d e K (1+ε) k := by
  obtain ⟨j,n,h,x,v,y,z,b,c,k,w,l,a,i,t,o,g,r⟩ :=
    SoftBarrier.full smoothForm complete pd pe (softSelection d e)
      (le_min zero_le_one (le_min pd.le pe.le)) (min_le_left _ _)
      (le_trans (min_le_right _ _) (min_le_left _ _))
      (le_trans (min_le_right _ _) (min_le_right _ _)) kp p u band
  exact ⟨j,n,h,x,v,y,z,k,i,t,softBarrierAt l a i o g r⟩

/-- The same smoothing works for every large relative factor. -/
theorem relativeSmooth (pd : 0<d) (pe : 0<e) (kp : 1≤K) (qt : 2≤q)
    (budget : K*(min 1 (min d e))^2≤q^k) :
    BarrierLink.UpperCount complete d e K q (k+24) ∧
    ∃ n:ℕ,1≤n ∧ 1+K*(min 1 (min d e))^2≤q^(55*n) ∧ SmoothBarrier d e K q n := by
  obtain ⟨b,c,l,a,n,t,v,w,F,u,⟨g,z⟩,x⟩ :=
    SoftBarrier.large smoothForm complete (le_min zero_le_one (le_min pd.le pe.le))
      (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
      (le_trans (min_le_right _ _) (min_le_right _ _)) kp qt
  exact ⟨BarrierLink.upper complete pd pe (softSelection d e) qt budget,
    n,t,v,softBarrierAt l a t u g (SoftBarrier.canonicalList g z x)⟩

#print axioms SmoothBarrier.realizes
#print axioms smallBarrierSmooth
#print axioms relativeSmooth
end RealRestart
