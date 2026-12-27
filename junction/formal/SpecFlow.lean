import RegBasis
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper Short.Vol Short.Green
namespace Short.RI
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r s x y z t a b c e d m n L K : R} {f g u v w F G h : R → R}

theorem boxDouble (hc : CompleteUnit R) (k : Box L K w) (q : Box L m f) :
    Reg L (I (I (wt w f))) := by
  apply ofBV
  apply BV.mono
  intro x y l xy yh
  have d := (k.mul q).map hc
  have z := interval (d.integral hc ⟨l,le_trans xy yh⟩)
    (d.integral hc ⟨le_trans l xy,yh⟩) l xy
    (fun _ i j => d _ ⟨le_trans l i,le_trans j yh⟩)
  grind

/-- Even and odd iterates separately have positive majorants. No change of
the speed, including at a discontinuity, is used for the oscillatory equation. -/
theorem negative (hc : CompleteUnit R) (hl : 0 ≤ L) (s : Density L w)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r) :
    ∃ u, Reg L u ∧ ∀ t, Inside L t → u t=a+b*t+(-r)*I (I (wt w u)) t := by
  obtain ⟨K,k⟩ := s.box
  have h0 : Inside L 0 := ⟨le_refl _,hl⟩
  have hk := le_trans (s.floor _ h0) (k _ h0).2
  obtain ⟨W,M,d,_,t⟩ := boundedSolve hc hl k hk ha hb hr
  let P := phi 0 0 r w
  let Q := fun U => phi a b r w (P U)
  have pbox (u) (p : Box L M u) : Box L (r*(L*(L*(K*M)))) (P u) := by
    intro x hx
    have g := (((k.mul p).map hc).map hc) x hx
    have := mul_nonneg hr g.1
    have := mul_le_mul_of_nonneg_left g.2 hr
    unfold P phi
    grind
  have pos (u) (p : Box L M u) : Nonneg L (Q u) := by
    intro x hx
    have := mul_nonneg hr ((((k.mul (pbox u p)).map hc).map hc) x hx).1
    have := mul_nonneg hb hx.1
    unfold Q phi
    grind
  have inc (u v) (p : Box L M u) (q : Box L M v) (l : Below L u v) :
      Below L (Q u) (Q v) :=
    phiMono hc a b hr k (pbox u p) (pbox v q) (phiMono hc 0 0 hr k p q l)
  have pw : Below L (P W) W := by
    intro x hx
    have e := t x hx
    have := mul_nonneg hb hx.1
    unfold phi at e
    unfold P phi
    grind
  have j : Box L M (P W) := fun x hx =>
    ⟨(pbox _ d x hx).1,le_trans (pw _ hx) (d _ hx).2⟩
  have cap : Below L (Q W) W := fun x hx =>
    le_trans (phiMono hc a b hr k j d pw x hx) (by rw [←t x hx]; exact le_refl _)
  obtain ⟨U,q,_,fix⟩ := Vol.fixed hc hl d pos inc cap
  have z : Reg L (P U) :=
    (((Pr.affine hc L 0 0).reg hc).add ((boxDouble hc k q).scale r))
  have y : Reg L U :=
    (((Pr.affine hc L a b).reg hc).add ((boxDouble hc k (pbox _ q)).scale r)).agree fix
  refine ⟨_,y.add (z.scale (-1)),?_⟩
  intro x hx
  rw [s.variation.linDouble y z hc (-1) hx]
  have v := fix x hx
  change U x=a+b*x+r*I (I (wt w (P U))) x at v
  have j' : P U x=r*I (I (wt w U)) x := by unfold P phi; grind
  grind

theorem oscillate (hc : CompleteUnit R) (hl : 0 ≤ L) (s : Density L w)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r) :
    ∃ X : Test L, ∃ g, Edge w L (-r) 0 X.val g ∧ X.val 0=a ∧ g 0=b ∧
      ∀ t, Inside L t → X.val t=a+b*t+(-r)*I (I (wt w X.val)) t := by
  obtain ⟨u,y,v⟩ := negative hc hl s ha hb hr
  have q := s.variation.mul y
  have m := Pr.primitive q hc
  have k := Pr.primitive (m.reg hc) hc
  refine ⟨⟨u,y⟩,_,⟨hc,((Pr.affine hc L a b).plus (k.scale hc (-r)) hc).change v,
    _,(Pr.const hc b).plus (m.scale hc (-r)) hc,?_⟩,?_,?_,v⟩
  · intro t _
    unfold wt
    grind
  · dsimp only
    rw [v _ ⟨le_refl _,hl⟩,(m.reg hc).zero hc hl]; grind
  · rw [q.zero hc hl]; grind

#print axioms oscillate

end Short.RI
