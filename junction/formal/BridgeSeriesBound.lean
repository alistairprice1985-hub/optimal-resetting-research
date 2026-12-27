import BridgeSeriesOps
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Moments
namespace Bridge
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}
variable [Euclidean R] {u q U V : C R} {f g : Nat → C R}

open Classical in
noncomputable def series (f : Nat → C R) : C R :=
  if l : ∃ u, Summed f u then Classical.choose l else real 0

theorem Absolute.summed (a : Absolute f) (hc : CompleteUnit R) :
    Summed f (series f) := by
  rw [series,dif_pos (a.existsSum hc)]
  exact Classical.choose_spec _

theorem Summed.value (a : Summed f u) : series f=u := by
  have v : ∃ t, Summed f t := ⟨u,a⟩
  rw [series,dif_pos v]
  exact Summed.unique (Classical.choose_spec v) a

theorem summableDom (_h : 0<a) (hb : 0≤b) (k : ∀ n, partialSum (fun i => mag (f i)) n ≤ A)
    (j : ∀ i, a*mag (g i) ≤ b*mag (f i)) (n : Nat) :
    a*partialSum (fun i => mag (g i)) n ≤ b*A := by
  rw [←Count.sum_scale]
  have l := Count.sum_mono (x:=fun i => a*mag (g i)) (y:=fun i => b*mag (f i))
    (n:=n) (fun i _ => j i)
  rw [Count.sum_scale (fun i => mag (f i))] at l
  exact le_trans l (mul_le_mul_of_nonneg_left (k n) hb)

theorem Absolute.compare (t : Absolute f) (h : 0<a) (hb : 0≤b)
    (j : ∀ i, a*mag (g i) ≤ b*mag (f i)) : Absolute g := by
  obtain ⟨A,k⟩ := t
  refine ⟨a⁻¹*(b*A),?_⟩
  intro n
  apply (mul_le_mul_iff_of_pos_left h).mp
  rw [←Semiring.mul_assoc,show a*a⁻¹=a⁻¹*a by grind,Field.inv_mul_cancel (by grind),
    Semiring.one_mul]
  exact summableDom h hb k j n

theorem seriesBound (hc : CompleteUnit R) (h : 0<a) (hb : 0≤b)
    (k : ∀ n, partialSum (fun i => mag (f i)) n ≤ A)
    (j : ∀ i, a*mag (g i) ≤ b*mag (f i)) :
    a*mag (series g) ≤ b*A := by
  have v : Absolute f := ⟨A,k⟩
  exact ((v.compare h hb j).summed hc).limit.bound h (summableDom h hb k j)

theorem closeAt (u : C R) (he : 0<e) : At u (fun z => mag (z-u)<e) := by
  obtain ⟨d,h,k⟩ := quarter he
  refine ⟨d,h,?_⟩
  intro x y i j
  unfold Close at i j
  exact lt_of_le_of_lt (inBox (u:=⟨x,y⟩-u) h (by simp; grind) (by simp; grind)) (by grind)

theorem smoothLipschitz {F : Map R} (A : R)
    (h : At u (fun v => mag (F v-F u)≤A*mag (v-u))) :
    Smooth0 F u := by
  have m : 0≤1+A^2 := by have := sq_nonneg (a:=A); grind
  have l : A≤1+A^2 := by have := sq_nonneg (a:=A-1); have := sq_nonneg (a:=A); grind
  have q (e : R) (he : 0<e) : At u (fun v => Close (F u).re e (F v).re ∧
      Close (F u).im e (F v).im) := by
    obtain ⟨d,k,o⟩ := posSlice he m
    apply (h.and (closeAt _ k)).imp
    intro v t
    have := YLow.product (show 0≤1+A^2 from m) (magNN (v-u)) (le_refl (1+A^2)) (le_of_lt t.2)
    have := mul_le_mul_of_nonneg_right l (magNN (v-u))
    have a := coordinates (F v-F u)
    simp only [subRe,subIm] at a
    unfold Close
    grind
  exact ⟨fun e he => (q e he).imp (fun _ k => k.1),
    fun e he => (q e he).imp (fun _ k => k.2)⟩

theorem smoothStep {F G : Map R}
    (h : At u (fun v => F v=F u+(v-u)*G v))
    (k : At u (fun v => mag (G v)≤A)) : Smooth0 F u := by
  apply smoothLipschitz A
  apply (h.and k).imp
  intro v t
  rw [t.1,show F u+(v-u)*G v-F u=(v-u)*G v by apply ext <;> simp <;> grind,magMul]
  have := mul_le_mul_of_nonneg_left t.2 (magNN (v-u))
  grind

#print axioms smoothStep

end Bridge
