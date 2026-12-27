import LaunchWindows

noncomputable section
namespace RealRestart.Launch
open Transition MeasureTheory ProbabilityTheory Stopped Prism.JunctionLink Arbor Set
variable {b c d e r t K L₁ L₂ x y q ε : ℝ} {n k : ℕ}
variable {w v z f h : ℝ→ℝ}
variable {g:Medium w v z b c d e K}
set_option maxHeartbeats 1600000

open Junction Optical.Taper Set
variable {s : ℕ → ℝ} {H B Z h₀ : ℝ}

/-- A finite selection of heights above m has a common strictly positive margin. -/
private theorem finiteMargin (f : ℕ → ℝ) (n : ℕ) (a m : ℝ)
    (ha : m < a) (h : ∀ i, i < n → m < f i) :
    ∃ b : ℝ, m < b ∧ b ≤ a ∧ ∀ i, i < n → b ≤ f i := by
  induction n with
  | zero => exact ⟨a,ha,le_rfl,fun i j => False.elim (by omega)⟩
  | succ n ih =>
    obtain ⟨b,l,u,q⟩ := ih (fun i j => h i (by omega))
    refine ⟨min b (f n),lt_min l (h _ (by omega)),(min_le_left _ _).trans u,?_⟩
    intro i j
    rcases Nat.lt_succ_iff.mp j |>.eq_or_lt with rfl | t
    · exact min_le_right _ _
    exact (min_le_left _ _).trans (q _ t)

/-- All sufficiently low strict targets separate the exact minimizers.
The same list of rates witnesses separation throughout an interval of heights. -/
theorem exactWindows (sz : StrictMono s) (sp : 0 < s 0)
    (pos : 0 < Z) (p : ∀ r, 0 ≤ r → B ≤ Z*f r ∧
      (B = Z*f r ↔ r ∈ (List.range n).map s)) :
    ∃ a, B/Z < a ∧ a < f 0 ∧ ∀ H, B/Z < H → H ≤ a → Windows f H n := by
  have positive (i : ℕ) := sp.trans_le (sz.monotone (Nat.zero_le i))
  have away (r : ℝ) (rp : 0 ≤ r) (q : ∀ i, s i ≠ r) : B/Z < f r := by
    rw [div_lt_iff₀ pos, mul_comm]
    apply lt_of_le_of_ne (p _ rp).1
    intro e
    obtain ⟨i,_,he⟩ := List.mem_map.mp ((p _ rp).2.mp e)
    exact q i he
  have u := away 0 le_rfl (fun i => (positive i).ne')
  let t := fun i : ℕ => (s i+s (i+1))/2
  have gap (i : ℕ) : s i < t i ∧ t i < s (i+1) := by
    have g := sz (show i < i+1 by omega)
    dsimp [t]
    constructor <;> linarith
  have steps (i : ℕ) (_ : i < n-1) : B/Z < f (t i) := by
    apply away _ ((positive i).trans (gap i).1).le
    intro j
    rcases le_or_gt j i with l | g
    · exact ((sz.monotone l).trans_lt (gap i).1).ne
    exact ((gap i).2.trans_le (sz.monotone (show i+1 ≤ j by omega))).ne'
  obtain ⟨a,va,ha,ta⟩ := finiteMargin (fun i => f (t i)) (n-1)
    ((B/Z + f 0)/2) (B/Z) (by linarith) steps
  refine ⟨a,va,by linarith,?_⟩
  intro H x y
  refine ⟨s,?_,fun i j => ⟨t i,(gap i).1,(gap i).2,y.trans (ta i (by omega))⟩⟩
  intro i j
  have z := ((p _ (positive i).le).2.mpr
    (List.mem_map.mpr ⟨i,List.mem_range.mpr j,rfl⟩))
  have eq : B/Z = f (s i) := (div_eq_iff pos.ne').mpr (z.trans (mul_comm _ _))
  exact ⟨positive i,eq.symm.trans_lt x⟩

/-- For all lengths and sufficiently large count scale, there is a smooth
medium admitting a whole interval of strict performance targets below
the no-reset time. The medium works for every target in this interval. -/
theorem windowDesign (kp : 1 ≤ K) (bp : 0 < b) (cp : 0 < c) (unit : b+c = 1)
    (l : 0 < L₁) (u : 0 < L₂) (big : 10^54 < (b*c)^3*psi K L₁ L₂) :
    ∃ k : ℕ, 1 ≤ k ∧ (b*c)^3*psi K L₁ L₂ ≤ 10^54*(k:ℝ) ∧
      ∃ w v : ℝ → ℝ, UnitNearVertex w ∧ UnitNearVertex v ∧
      ∃ g : Medium flat w v b c L₁ L₂ K, ∃ π Y, Runs g π Y ∧
      ∃ m a : ℝ, 0 < m ∧ m < a ∧ a < reported g π Y 0 ∧
        (∀ H, m < H → H ≤ a → Windows (reported g π Y) H k) := by
  obtain ⟨k,p,bnd,x,y,Z,B,xp,xy,zp,bp',_,menu⟩ :=
    fixedPrescription kp bp cp unit l u big
  let d := (y-x)/((k:ℝ)+1)
  have kd : 0 < (k:ℝ)+1 := by positivity
  have dp : 0 < d := div_pos (by linarith) kd
  have ed : ((k:ℝ)+1)*d = y-x := mul_div_cancel₀ _ kd.ne'
  let s := fun i : ℕ => x+(i:ℝ)*d+d
  have inc : StrictMono s := by
    intro i j ij
    have l : (i:ℝ) < (j:ℝ) := by exact_mod_cast ij
    exact add_lt_add_left (add_lt_add_right (mul_lt_mul_of_pos_right l dp) _) _
  have pos : x < s 0 := by simp [s,dp]
  have v : s k = y := by dsimp [s]; linarith
  let qs := (List.range k).map s
  have ln : qs.length = k := by simp [qs]
  have ins : ∀ r ∈ qs, x < r ∧ r < y := by
    intro r hr
    obtain ⟨i,j,rfl⟩ := List.mem_map.mp hr
    exact ⟨pos.trans_le (inc.monotone (Nat.zero_le i)),(inc (List.mem_range.mp j)).trans_eq v⟩
  obtain ⟨w,v,d,e,g,π,Y,r,h⟩ := menu qs (by omega) ln.le ins
  obtain ⟨a,ma,h₀,z⟩ := exactWindows inc (xp.trans pos) zp h
  exact ⟨k,p,bnd,w,v,d,e,g,π,Y,r,B/Z,a,div_pos bp' zp,ma,h₀,z⟩

#print axioms exactWindows
#print axioms windowDesign

end RealRestart.Launch
