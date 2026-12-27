import VolVariation
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper
namespace Short.Vol
open Short.Taylor
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {L a b K M t : R} {f g h F G : R → R}

/-- Comparison from a local error bounded by mesh times variation. -/
theorem patchVariation (hc : CompleteUnit R) (hl : 0 ≤ L)
    (inc : ∀ a b, 0 ≤ a → a ≤ b → b ≤ L → F a ≤ F b)
    (err : ∀ a b, 0 ≤ a → a ≤ b → b ≤ L → g a-g b ≤ (b-a)*(F b-F a)) :
    g 0 ≤ g L := by
  by_cases e : L=0
  · rw [e]; exact le_refl _
  have l : 0 < L := by grind
  by_cases n : g L < g 0
  · have y := inc 0 L (le_refl _) hl (le_refl _)
    let c := 1+F L-F 0
    have cp : 0 < c := by unfold c; grind
    let u := g 0-g L
    have up : 0 < u := by unfold u; grind
    let d := u*c⁻¹
    have dp := mul_pos up (inv_pos_iff.mpr cp)
    have cd : d*c=u := by have := Field.inv_mul_cancel (a:=c) (by grind); unfold d; grind
    have p := Geo.patch (g:=fun x => g x+d*F x) hc l dp (by
      intro a b i j k t
      have v := inc a b i j k
      have r := err a b i j k
      have := mul_le_mul_of_nonneg_right (le_of_lt t) (show 0 ≤ F b-F a by grind)
      unfold d
      grind)
    dsimp only at p
    unfold c u at cd
    unfold d at *
    grind
  grind

theorem BV.estimate (hc : CompleteUnit R) (p : BV L f) (q : BV L g) (s : BV L h)
    (a : Below L f (lin g t h)) : Below L (I f) (lin (I g) t (I h)) := by
  obtain ⟨F,u⟩ := p
  obtain ⟨G,v⟩ := q
  obtain ⟨H,w⟩ := s
  intro x hx
  have z : Inside L 0 := ⟨le_refl _,le_trans hx.1 hx.2⟩
  have i := (u.integral hc z).zero
  have j := (v.integral hc z).zero
  have k := (w.integral hc z).zero
  have tp := sq_nonneg (a:=t)
  have ht : -(1+t^2) ≤ t ∧ t ≤ 1+t^2 := by
    have := sq_nonneg (a:=t-1)
    have := sq_nonneg (a:=t+1)
    grind
  have e := patchVariation (F:=fun y => F y+G y+(1+t^2)*H y)
      (g:=fun y => I g y+t*I h y-I f y) hc hx.1 (by
        intro l r b c d
        have rl := le_trans d hx.2
        have := u.inc b c rl
        have := v.inc b c rl
        have := mul_le_mul_of_nonneg_left (w.inc b c rl) (show 0 ≤ 1+t^2 by grind)
        grind) (by
        intro l r b c d
        have rl := le_trans d hx.2
        have := u.local hc b c rl
        have := v.local hc b c rl
        have := sand ht (w.local hc b c rl)
        have o := a l ⟨b,le_trans c rl⟩
        unfold lin at o
        have := mul_le_mul_of_nonneg_left o (show 0 ≤ r-l by grind)
        grind)
  unfold lin
  dsimp only at e
  rw [i,j,k] at e
  grind

theorem zeroBV (L : R) : BV L (fun _ => 0) := BV.mono (fun _ _ _ _ _ => le_refl _)

theorem zeroPrim (hc : CompleteUnit R) {x : R} (hx : Inside L x) : I (fun _ => 0) x=0 := by
  obtain ⟨z,d⟩ := ftc hc (show Regular (fun _ : R => (0:R)) from ⟨_,D.const _⟩)
  exact sameD hc d (D.const _) z (fun _ _ => rfl) x hx

noncomputable def bvOp (hc : CompleteUnit R) (L : R) : Op L where
  T := I
  good := BV L
  poly := powersBV _
  maps := fun p => p.map hc
  nn := by
    intro f q e x hx
    have d := BV.estimate (t:=0) hc (zeroBV L) q (zeroBV L)
      (by intro y h; unfold lin; have := e y h; grind) x hx
    unfold lin at d
    rw [zeroPrim hc hx] at d
    grind
  compare := by
    intro f g t p q e x hx
    have d := BV.estimate (t:=t) hc p (zeroBV L) q
      (by intro y h; unfold lin; have u := e y h; unfold scale at u; grind) x hx
    unfold lin at d
    unfold scale
    rw [zeroPrim hc hx] at d
    grind
  linear := by
    intro f g h t p q s e x hx
    have i := BV.estimate (t:=t) hc p q s
      (by intro y hy; unfold lin; rw [e y hy]; exact le_refl _) x hx
    have j := BV.estimate (t:=-t) hc q p s
      (by intro y hy; unfold lin; rw [e y hy]; grind) x hx
    unfold lin at i j
    grind

structure BVSpeed (L : R) (w : R → R) : Prop where
  variation : BV L w
  floor : ∀ x, Inside L x → 1 ≤ w x

noncomputable def bvKernel (hc : CompleteUnit R) (s : BVSpeed L f) : Kernel L where
  I := bvOp hc L
  w := f
  speed := s.floor
  closed := fun p => s.variation.mul p
  powers := integralPower hc

#print axioms bvKernel
end Short.Vol
