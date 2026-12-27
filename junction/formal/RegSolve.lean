import RegPair
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper Short.Vol Short.Green
namespace Short.RI
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r s x y z t a b c e d m n L K : R} {f g u v w F G h : R → R}

theorem Reg.agree (p : Reg L f) (ok : ∀ t, Inside L t → g t=f t) : Reg L g := by
  intro e he
  obtain ⟨F,u⟩ := p e he
  refine ⟨F,u.inc,?_⟩
  intro a b ha ab hb
  rw [ok _ ⟨le_trans ha ab,hb⟩,ok _ ⟨ha,le_trans ab hb⟩]
  exact u.diff a b ha ab hb

noncomputable def drive (w f : R → R) (r : R) (g : R → R) :=
  fun t => f t+r*I (I (wt w g)) t

/-- Initial value problem with a nonnegative regulated free term.
The monotone construction is over all bounded functions. The fixed
point itself is regulated as a consequence of its equation. -/
theorem positive (hc : CompleteUnit R) (hl : 0 ≤ L) (s : Density L w)
    (hr : 0 ≤ r) (p : Reg L f) (b : Box L a f) :
    ∃ u, Reg L u ∧ ∀ t, Inside L t → u t=drive w f r u t := by
  obtain ⟨K,k⟩ := s.box
  have h0 : Inside L 0 := ⟨le_refl _,hl⟩
  have hk := le_trans (s.floor _ h0) (k _ h0).2
  have ha := le_trans (b 0 h0).1 (b 0 h0).2
  obtain ⟨W,M,d,_,t⟩ := boundedSolve hc hl k hk ha (le_refl _) hr
  have cap : Below L (drive w f r W) W := by
    intro z hz
    have h := t z hz
    have := (b z hz).2
    unfold phi at h
    unfold drive
    grind
  have nn (g) (q : Box L M g) : Nonneg L (drive w f r g) := by
    intro x hx
    have := mul_nonneg hr ((((k.mul q).map hc).map hc) x hx).1
    have := (b x hx).1
    unfold drive
    grind
  have monoD (g h) (a₁ : Box L M g) (a₂ : Box L M h) (e : Below L g h) :
      Below L (drive w f r g) (drive w f r h) := by
    intro x hx
    have o := phiMono hc 0 0 hr k a₁ a₂ e x hx
    unfold phi at o
    unfold drive
    grind
  obtain ⟨U,q,_,fix⟩ := Vol.fixed hc hl d nn monoD cap
  have inc : BV L (I (I (wt w U))) := by
    apply BV.mono
    intro x y l xy yh
    have d := (k.mul q).map hc
    have z := interval (d.integral hc ⟨l,le_trans xy yh⟩)
      (d.integral hc ⟨le_trans l xy,yh⟩) l xy
      (fun _ i j => d _ ⟨le_trans l i,le_trans j yh⟩)
    grind
  exact ⟨U,(p.add ((ofBV inc).scale r)).agree fix,fix⟩

theorem Reg.linDouble (sw : Reg L w) (p : Reg L f) (q : Reg L g)
    (hc : CompleteUnit R) (a : R) (ht : Inside L t) :
    I (I (wt w (fun x => f x+a*g x))) t =
    I (I (wt w f)) t+a*I (I (wt w g)) t := by
  have x := ofBV ((sw.mul p).map hc)
  have y := ofBV ((sw.mul q).map hc)
  have z := ofBV ((sw.mul (p.add (q.scale a))).map hc)
  rw [←x.linI y hc a ht]
  apply z.equalI (x.add (y.scale a)) hc ht
  intro u hu
  rw [show wt w (fun x => f x+a*g x)=(fun x => wt w f x+a*wt w g x) by
    funext i; unfold wt; grind]
  exact (sw.mul p).linI (sw.mul q) hc a hu

#print axioms positive

theorem signed (hc : CompleteUnit R) (hl : 0 ≤ L) (s : Density L w)
    (hr : 0 ≤ r) (p : Reg L f) :
    ∃ u, Reg L u ∧ ∀ t, Inside L t → u t=drive w f r u t := by
  obtain ⟨B,h,k⟩ := p.bound
  have b : Box L (2*B) (fun x => f x+B) := fun x i => by have := k x i; grind
  obtain ⟨u,j,a⟩ := positive hc hl s hr (p.add (regularC B)) b
  obtain ⟨v,z,q⟩ := positive hc hl s hr (regularC B)
    (show Box L B (fun _ => B) from fun _ _ => ⟨le_of_lt h,le_refl _⟩)
  refine ⟨_,j.add (z.scale (-1)),?_⟩
  intro x hx
  have i := a x hx
  have t := q x hx
  unfold drive at *
  rw [s.variation.linDouble j z hc (-1) hx]
  grind

theorem Pr.ident (hc : CompleteUnit R) : Pr L (fun t => t) (fun _ => 1) := by
  refine ⟨regularC 1,?_⟩
  intro x hx
  have p := integralPower hc 0 x hx
  rw [show mono 0=(fun _ : R => (1:R)) by funext y; unfold mono; rw [Semiring.pow_zero],
      show mono 1=(fun t : R => t) by funext y; unfold mono; rw [Semiring.pow_succ,Semiring.pow_zero]; grind] at p
  simp only [Semiring.natCast_succ,Semiring.natCast_zero] at p
  grind

theorem lineI (hc : CompleteUnit R) (t : R) (hx : Inside L x) : I (fun _ => t) x=t*x := by
  have a := (Pr.ident (L:=L) hc).scale hc t
  have k := a.eqn x hx
  simp only [Semiring.mul_one] at k
  grind

#print axioms signed
end Short.RI
