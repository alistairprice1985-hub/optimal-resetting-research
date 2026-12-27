import SoftBarrierReal
import FineMaximum

noncomputable section
namespace RealRestart.Spacing
open Optical.Taper Optical.Taper.Fine Arbor Prism.JunctionLink

variable {K d e L₁ L₂ q x ε : ℝ} {n : ℕ}
set_option maxHeartbeats 1600000

/-- Strict barriers on smooth arms with unit collars, at the single
junction b = min(1,d,e)/2. The path has density one. -/
def FixedSmooth (K d e q : ℝ) (n : ℕ) :=
  let b := min 1 (min d e)/2
  ∃ w v, UnitNearVertex w ∧ UnitNearVertex v ∧
    ∃ g : Medium flat w v b (1-b) d e K,
      FirstVisitMeans g (physicalMean g complete) ∧
      Robust.Selected n q (physicalMean g complete) ∧
      Achieves q (physicalMean g complete) n

/-- Smooth arms and unit path with arbitrary junction. Equality at
a separating point is allowed. -/
def SmoothPossible (K : ℝ) (lengths : ℝ → ℝ → Prop) (q : ℝ) (n : ℕ) :=
  ∃ d e, lengths d e ∧ ∃ b c w v, UnitNearVertex w ∧ UnitNearVertex v ∧
    ∃ g : Medium flat w v b c d e K,
      FirstVisitMeans g (physicalMean g complete) ∧ Achieves q (physicalMean g complete) n

theorem toFixed (h : SmoothBarrier d e K q n) (i : 1≤n) (l : x≤q) :
    FixedSmooth K d e x n := by
  obtain ⟨w,u,g,p,_,a,_⟩ := h
  have s := relax (RealRestart.canonical g) p l
  exact ⟨w,w,u,u,g,a,s,achieves s i⟩

theorem softCheap (kp : 1≤K) (l : 0<L₁) (r : 0<L₂) (em : ε≤1) :
    ∃ k:ℕ, 1≤k ∧ FixedSmooth K L₁ L₂ (1+ε) k := by
  have a := le_min (show (0:ℝ)≤1 by norm_num) (le_min l.le r.le)
  have b := min_le_right (1:ℝ) (min L₁ L₂)
  obtain ⟨_,_,z,t,k,i,_,_,_,u,⟨g,h⟩,s⟩ :=
    SoftBarrier.large smoothForm complete a (min_le_left _ _)
      (b.trans (min_le_left _ _)) (b.trans (min_le_right _ _)) kp le_rfl
  have y := softBarrierAt z t i u g (SoftBarrier.canonicalList g h s)
  exact ⟨k,i,toFixed y i (by linarith)⟩

theorem softCoarse (kp : 1≤K) (l : 0<L₁) (r : 0<L₂) (big : 10^41≤Phi K L₁ L₂)
    (ep : 0<ε) (em : ε≤1) (h : 1-Real.log ε ≤4000*(1+Real.log (Phi K L₁ L₂))) :
    ∃ k:ℕ, 1≤k ∧ law (Phi K L₁ L₂) (1-Real.log ε)≤10^13*k ∧
      FixedSmooth K L₁ L₂ (1+ε) k := by
  let T := stock K L₁ L₂
  have p : Phi K L₁ L₂≤2+T := lengthBound kp l r
  have u : 1≤T := by linarith
  obtain ⟨a,b,c⟩ := clipped u ep em
  obtain ⟨j,n,_,d,_,e,_,k,i,z,q⟩ := smallBarrierSmooth l r kp (ep.trans_le a) b c
  have m := clipCounts u ep em h (by linarith) p d e
  have g : ((j:ℝ)+1)*(n+1)≤8388608*(k:ℝ) := by exact_mod_cast z
  exact ⟨k,i,by linarith [Nat.cast_nonneg (α:=ℝ) k],toFixed q i (by linarith)⟩

theorem softFine (kp : 1≤K) (l : 0<L₁) (r : 0<L₂) (big : 10^41≤Phi K L₁ L₂)
    (ep : 0<ε) (h : 4000*(1+Real.log (Phi K L₁ L₂))≤1-Real.log ε) :
    ∃ k:ℕ, 1≤k ∧ law (Phi K L₁ L₂) (1-Real.log ε)≤10^29*k ∧
      FixedSmooth K L₁ L₂ (1+ε) k := by
  -- Retain the actual junction in the capacity argument.
  obtain ⟨u,k,i,_,_⟩ := polynomialOrder kp l r
  have a := (scorePhi kp i).2.2
  have b := pow_le_pow_left₀ (by positivity) big 4
  obtain ⟨M,_,z,H⟩ := capacity complete kp i (by linarith)
  have d : Phi K L₁ L₂≤10^23*(M:ℝ) := by
    apply unquartic (by positivity)
    rw [mul_pow]
    linarith [show (0:ℝ)≤(M:ℝ)^4 by positivity]
  obtain ⟨m,t,w,xn,nx,q⟩ := cropBound big d
  obtain ⟨j,p,I,s,A,f,v⟩ := layout q nx xn ep h
  rw [junctionOfIndex i] at H
  obtain ⟨w₁,w₂,p₁,p₂,g,y⟩ := H m t w j (scale p) (node (shrink p)) f v smoothForm
  have S := relax (RealRestart.canonical g) y (show 1+ε≤1+scale p^13 by linarith)
  exact ⟨j,I,s,w₁,w₂,nearVertex p₁,nearVertex p₂,g,realization g,S,achieves S I⟩

theorem smoothResolutionLower (kp : 1≤K) (l : 0<L₁) (r : 0<L₂) (ep : 0<ε) (em : ε≤1) :
    ∃ k:ℕ, 1≤k ∧ law (Phi K L₁ L₂) (1-Real.log ε)≤10^41*k ∧
      FixedSmooth K L₁ L₂ (1+ε) k := by
  by_cases big : 10^41≤Phi K L₁ L₂
  · by_cases h : 1-Real.log ε ≤4000*(1+Real.log (Phi K L₁ L₂))
    · obtain ⟨k,i,y,q⟩ := softCoarse kp l r big ep em h
      exact ⟨k,i,by linarith [Nat.cast_nonneg (α:=ℝ) k],q⟩
    obtain ⟨k,i,y,q⟩ := softFine kp l r big ep (le_of_not_ge h)
    exact ⟨k,i,by linarith [Nat.cast_nonneg (α:=ℝ) k],q⟩
  obtain ⟨k,u,m⟩ := softCheap kp l r em
  refine ⟨k,u,?_,m⟩
  have q : (1:ℝ)≤k := by exact_mod_cast u
  apply (min_le_left _ _).trans
  linarith

theorem smoothLowerBound (kp : 1≤K) (l : 0<L₁) (r : 0<L₂) (ep : 0<ε) (em : ε≤1) :
    ∃ k:ℕ, 1≤k ∧ law (Phi K L₁ L₂) (1-Real.log ε)≤10^41*k ∧
      Witness UnitNearVertex K L₁ L₂ (1+ε) k := by
  obtain ⟨k,i,h,w,v,a,b,g,_,s,y⟩ := smoothResolutionLower kp l r ep em
  exact ⟨k,i,h,_,_,w,v,a,b,g,s,y⟩

/-- A two-sided law for the actual maximum in a specified class. -/
def SmoothOrderFor (K L₁ L₂ ε : ℝ) (P : ℕ → Prop) :=
  ∃ n : ℕ, Largest P n ∧ 1≤n ∧ resolutionScale (Phi K L₁ L₂) ε≤10^41*(n:ℝ) ∧
    (n:ℝ)≤10^28*resolutionScale (Phi K L₁ L₂) ε

/-- The lower construction has fixed smooth attachments and strict
barriers. The upper estimate only needs the weak barrier condition
for a medium within the given length caps. -/
theorem smoothIntermediate (kp : 1≤K) (l : 0<L₁) (r : 0<L₂) (ep : 0<ε) (em : ε≤1)
    {P : ℕ → Prop} (c : ∀ n, FixedSmooth K L₁ L₂ (1+ε) n → P n)
    (d : ∀ n, P n → Possible K (fun a b => a≤L₁ ∧ b≤L₂) (Achieves (1+ε)) n) :
    SmoothOrderFor K L₁ L₂ ε P := by
  obtain ⟨k,i,x,t⟩ := smoothResolutionLower kp l r ep em
  have ub (n : ℕ) (u : P n) : (n:ℝ)≤10^28*law (Phi K L₁ L₂) (1-Real.log ε) := by
    obtain ⟨_,_,p,_,_,_,_,_,g,h⟩ := d n u
    exact ceiling l r g p.1 p.2 ep em h
  obtain ⟨n,a,u⟩ := peak ⟨k,c k t⟩ ub
  have w := a.2 k (c k t)
  obtain ⟨_,_,_,y⟩ := ceilingPhi kp l.le r.le
  unfold SmoothOrderFor
  rw [resolutionScale_eq (by linarith) ep em]
  exact ⟨n,a,i.trans w,x.trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr w) (by positivity)),u⟩

theorem smoothClassAt (kp : 1≤K) (l : 0<L₁) (r : 0<L₂) (ep : 0<ε) (em : ε≤1)
    {lengths : ℝ → ℝ → Prop} (full : lengths L₁ L₂)
    (cap : ∀ a b, lengths a b → a≤L₁ ∧ b≤L₂) :
    SmoothOrderFor K L₁ L₂ ε (SmoothPossible K lengths (1+ε)) := by
  apply smoothIntermediate kp l r ep em
  · intro n t
    obtain ⟨w,v,i,j,g,p,_,u⟩ := t
    exact ⟨_,_,full,_,_,w,v,i,j,g,p,u⟩
  intro n t
  obtain ⟨a,b,p,_,_,_,_,_,_,g,_,u⟩ := t
  exact ⟨a,b,cap a b p,_,_,_,_,_,g,u⟩

/-- The same two-sided resolution law holds for smooth collared
arms with a unit path at both exact lengths and length caps. It also
holds for the fixed junction with strict separating barriers. -/
theorem smoothResolutionOrder (kp : 1≤K) (l : 0<L₁) (r : 0<L₂) (ep : 0<ε) (em : ε≤1) :
    SmoothOrderFor K L₁ L₂ ε (FixedSmooth K L₁ L₂ (1+ε)) ∧
    SmoothOrderFor K L₁ L₂ ε (SmoothPossible K (fun d e => d=L₁ ∧ e=L₂) (1+ε)) ∧
    SmoothOrderFor K L₁ L₂ ε (SmoothPossible K (fun d e => d≤L₁ ∧ e≤L₂) (1+ε)) := by
  refine ⟨smoothIntermediate kp l r ep em (fun _ h => h) ?_,
    smoothClassAt kp l r ep em ⟨rfl,rfl⟩ (fun _ _ h => ⟨h.1.le,h.2.le⟩),
    smoothClassAt kp l r ep em ⟨le_rfl,le_rfl⟩ (fun _ _ h => h)⟩
  intro n t
  obtain ⟨_,_,_,_,g,_,_,u⟩ := t
  exact ⟨L₁,L₂,⟨le_rfl,le_rfl⟩,_,_,_,_,_,g,u⟩

#print axioms smoothResolutionLower
#print axioms smoothLowerBound
#print axioms smoothIntermediate
#print axioms smoothResolutionOrder
end RealRestart.Spacing
