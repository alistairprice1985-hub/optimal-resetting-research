import VolBounded
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper
namespace Short.Vol
open Short.Taylor
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c r L K M : R} {w f g : R → R}

theorem shiftD (p : D f g) (hb : 0 ≤ b) :
    D (fun x => f (b+x)) (fun x => g (b+x)) := by
  apply D.ofJet
  intro x hx
  obtain ⟨s,l,v,d,k⟩ := p.jet (b+x) (by grind)
  refine ⟨s,l,v,d,?_⟩
  intro h u t q
  rw [show b+(x+h)=b+x+h by grind]
  exact k h u t (by grind)

noncomputable def phi (a b r : R) (w f : R → R) (x : R) :=
  a+b*x+r*I (I (wt w f)) x

theorem phiD (a b r : R) (p : D (I (I (wt w f))) (I (wt w f))) :
    D (phi a b r w f) (fun x => b+r*I (wt w f) x) := by
  apply (((D.const a).add (scaled b D.id)).add (scaled r p)).eq
  intro x _
  unfold scale
  grind

theorem Box.mul (p : Box L K w) (q : Box L M f) : Box L (K*M) (wt w f) := by
  intro x hx
  obtain ⟨l,u⟩ := p x hx
  obtain ⟨i,j⟩ := q x hx
  exact ⟨mul_nonneg l i, YLow.product l i u j⟩

theorem supersolution (hc : CompleteUnit R) (hl : 0 ≤ L) (s : Speed L w)
    (bound : Box L K w) (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r) :
    ∃ W M, Box L M W ∧ Below L (phi a b r w W) W := by
  have h0 := bound 0 ⟨le_refl _,hl⟩
  have hk := le_trans h0.1 h0.2
  have nn := mul_nonneg (mul_nonneg (mul_nonneg hr hl) hk) (show 0 ≤ 1+L by grind)
  obtain ⟨n,t,_⟩ := DiskProof.stepCount hc (zero_lt_one (R:=R))
    (show 0 < 1+r*L*K*(1+L) by grind)
  let A := 1+a+b
  have pa : 0 ≤ A := by unfold A; grind
  let W := fun x => A*(1+x)^(n+1)
  have d : D W (fun x => A*(((n+1:Nat):R)*(1+x)^n)) :=
    scaled A (shiftD (mdD (n+1)) zero_le_one)
  have box (x : R) : Box x (W x) W := by
    intro y hy
    have yp : 0 < 1+y := by have := hy.1; grind
    exact ⟨mul_nonneg pa (High.pow_nn (le_of_lt yp) _),
      mul_le_mul_of_nonneg_left (Moments.pow_le yp (by have := hy.2; grind) _) pa⟩
  refine ⟨W, W L,box L,?_⟩
  obtain ⟨v,dw⟩ := s.regular
  have p : Regular (wt w W) := ⟨_,dw.mul d⟩
  obtain ⟨i,j⟩ := ftc hc (show Regular (I (wt w W)) from ⟨_,(ftc hc p).2⟩)
  apply compareD hc (phiD a b r j) d
  · unfold phi W A
    rw [i,show (1:R)+0=1 by grind,Semiring.one_pow]
    grind
  intro x hx
  have xn := hx.1
  have xl := hx.2
  have l := (((bound.restrict xl).mul (box x)).map hc x ⟨xn,le_refl _⟩).2
  have u := mul_le_mul_of_nonneg_left l hr
  have p1 := High.pow_mono (show 1 ≤ 1+x by grind) (Nat.zero_le n)
  rw [Semiring.pow_zero] at p1
  have p2 := mul_le_mul_of_nonneg_left p1 pa
  have p3 : 0 ≤ A*(1+x)^n := by grind
  have p4 := YLow.product xn (show 0 ≤ 1+x by grind) xl (show 1+x ≤ 1+L by grind)
  have p5 := mul_le_mul_of_nonneg_left p4 (mul_nonneg (mul_nonneg hr hk) p3)
  have p6 := mul_le_mul_of_nonneg_right (le_of_lt t) p3
  unfold W at u
  rw [Semiring.pow_succ] at u
  rw [Semiring.natCast_succ]
  have h : b ≤ A := by unfold A; grind
  grind

#print axioms supersolution
end Short.Vol
