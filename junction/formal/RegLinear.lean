import RegPrimitive
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper Short.Vol Short.Green
namespace Short.RI
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r s x y z t a b c e d m n L K A B : R} {f g u v w F G h : R → R}
theorem Reg.estimate (hc : CompleteUnit R) (p : Reg L f) (q : Reg L g) (s : Reg L h)
    (a : Below L f (lin g t h)) : Below L (I f) (lin (I g) t (I h)) := by
  intro x hx
  have z : Inside L 0 := ⟨le_refl _,le_trans hx.1 hx.2⟩
  have i := (p.integral hc z).zero
  have j := (q.integral hc z).zero
  have k := (s.integral hc z).zero
  have tp := sq_nonneg (a:=t)
  have ht : -(1+t^2) ≤ t ∧ t ≤ 1+t^2 := by
    have := sq_nonneg (a:=t-1)
    have := sq_nonneg (a:=t+1)
    grind
  apply tight (K:=(3+t^2)*(x+1)) (mul_pos (by grind) (by have := hx.1; grind))
  intro δ hd
  obtain ⟨F,u⟩ := p δ hd
  obtain ⟨G,v⟩ := q δ hd
  obtain ⟨H,w⟩ := s δ hd
  have e := patchVariation (F:=fun y => F y+G y+(1+t^2)*H y)
      (g:=fun y => I g y+t*I h y-I f y+δ*(3+t^2)*y) hc hx.1 (by
        intro l r b c d
        have rl := le_trans d hx.2
        have := u.inc l r b c rl
        have := v.inc l r b c rl
        have := mul_le_mul_of_nonneg_left (w.inc l r b c rl) (show 0 ≤ 1+t^2 by grind)
        grind) (by
        intro l r b c d
        have rl := le_trans d hx.2
        have := u.error p hc b c rl
        have := v.error q hc b c rl
        have := sand ht (w.error s hc b c rl)
        have o := a l ⟨b,le_trans c rl⟩
        unfold lin at o
        have := mul_le_mul_of_nonneg_left o (show 0 ≤ r-l by grind)
        grind)
  unfold lin
  dsimp only at e
  rw [i,j,k] at e
  have := mul_pos hd (show 0 < 3+t^2 by grind)
  grind

noncomputable def regOp (hc : CompleteUnit R) (L : R) : Op L where
  T := I
  good := Reg L
  poly := fun n => ofBV (powersBV _ n)
  maps := fun p => ofBV (p.map hc)
  nn := by
    intro f q e x hx
    have d := Reg.estimate (t:=0) hc (ofBV (zeroBV L)) q (ofBV (zeroBV L))
      (by intro y h; unfold lin; have := e y h; grind) x hx
    unfold lin at d
    rw [zeroPrim hc hx] at d
    grind
  compare := by
    intro f g t p q e x hx
    have d := Reg.estimate (t:=t) hc p (ofBV (zeroBV L)) q
      (by intro y h; unfold lin; have u := e y h; unfold scale at u; grind) x hx
    unfold lin at d
    unfold scale
    rw [zeroPrim hc hx] at d
    grind
  linear := by
    intro f g h t p q s e x hx
    have i := Reg.estimate (t:=t) hc p q s
      (by intro y hy; unfold lin; rw [e y hy]; exact le_refl _) x hx
    have j := Reg.estimate (t:=-t) hc q p s
      (by intro y hy; unfold lin; rw [e y hy]; grind) x hx
    unfold lin at i j
    grind

structure Density (L : R) (w : R → R) : Prop where
  variation : Reg L w
  floor : ∀ x, Inside L x → 1 ≤ w x

noncomputable def kernel (hc : CompleteUnit R) (s : Density L f) : Kernel L where
  I := regOp hc L
  w := f
  speed := s.floor
  closed := fun p => s.variation.mul p
  powers := integralPower hc


#print axioms kernel
end Short.RI
