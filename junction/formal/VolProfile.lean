import VolExist
import VolIdentity
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper
namespace Short.Vol
open Short.Taylor
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {b c r : R} {w f g u v : R → R}
variable {C S A B : R → R → R} {P T V W : R → Jet R}

theorem agreeZero (d : D f g) (e : D u v) (p : ∀ x, 0 < x → f x=u x) : f 0=u 0 := by
  have step {F G : R → R} (a : D F G) (h : ∀ x, 0 < x → F x=0) : F 0 ≤ 0 := by
    by_cases k : 0 < F 0
    · obtain ⟨s,i,w,z,j⟩ := a.jet 0 (le_refl _)
      obtain ⟨t,m,l⟩ := keepsign k (t:=(0:R)) (le_refl _) zero_le_one
        ((Bdd.const (G 0)).add (Bdd.rate.mul z))
      obtain ⟨x,n,q,y⟩ := smaller i m
      have := l x (by grind) y
      have a := j x (by grind) q (by grind)
      rw [h _ (by grind)] at a
      grind
    grind
  have := step (d.sub e) (by intro x hx; rw [p x hx]; grind)
  have := step (e.sub d) (by intro x hx; rw [p x hx]; grind)
  grind

theorem Matches.origin (z : Matches b c C S B P T V W)
    (hc : CompleteUnit R) (t : Transfer 1 w C S) : (P 0).v=I (I w) 1 := by
  have q := (t.pair hc zero_lt_one).cos
  have l := endpoint (zero_le_one (R:=R))
  have p := q.entire l
  obtain ⟨Z,h⟩ := p.offset.realize hc
  have e : (P 0).v=(Z 0).v := by
    apply agreeZero z.mean.diff h.curve.diff
    intro x hx
    have d := transferOffset p (q.represent hc q l) h.val (le_of_lt hx)
    rw [cosInit] at d
    have j := (z.identify x (le_of_lt hx)).1
    have a : x*(P x).v=x*(Z x).v := by grind
    exact le_antisymm (YLow.cancel hx (by grind)) (YLow.cancel hx (by grind))
  rw [e,h.val.zero p.offset]
  change I (I (wt w (mono 0))) 1=I (I w) 1
  have a : wt w (mono 0)=w := by
    funext x
    unfold wt mono
    rw [Semiring.pow_zero]
    grind
  rw [a]

theorem Matches.primitive (z : Matches b c C S B P T V W)
    (hc : CompleteUnit R) (t : Transfer 1 w C S) (hr : 0 ≤ r) :
    (P r).v=I (I (wt w (C r))) 1 := by
  have q := (t.pair hc zero_lt_one).cos
  have d := q.equation r hr
  change ∀ x, Inside 1 x → C r x=x^0+r*I (I (wt w (C r))) x at d
  by_cases a : r=0
  · subst r
    rw [z.origin hc t]
    have first : ∀ x, Inside 1 x → wt w (C 0) x=w x := by
      intro x hx
      unfold wt
      rw [d x hx,Semiring.pow_zero]
      grind
    obtain ⟨_,p⟩ := t.speed.regular
    obtain ⟨_,_,g,_⟩ := t.cos 0 (le_refl _)
    obtain ⟨i,u⟩ := ftc hc (show Regular (wt w (C 0)) from ⟨_,p.mul g⟩)
    obtain ⟨j,v⟩ := ftc hc t.speed.regular
    obtain ⟨y,U⟩ := ftc hc (show Regular (I (wt w (C 0))) from ⟨_,u⟩)
    obtain ⟨k,V⟩ := ftc hc (show Regular (I w) from ⟨_,v⟩)
    exact (sameD hc U V (by rw [y,k]) (sameD hc u v (by rw [i,j]) first)
      _ (endpoint zero_le_one)).symm
  have e := d 1 (endpoint zero_le_one)
  rw [Semiring.pow_zero] at e
  have := (z.identify r hr).1
  have l : 0 < r := by grind
  exact le_antisymm (YLow.cancel l (by grind)) (YLow.cancel l (by grind))

theorem Matches.formula (z : Matches b c C S B P T V W)
    (hc : CompleteUnit R) (t : Transfer 1 w C S) (hr : 0 ≤ r) (X Y : R → Jet R) :
    val (profile P T V W X Y) r=I (I (wt w (C r))) 1 + S r 1*(X r).v +
      (C r b+r*S r b*(X r).v)*B r c*(Y r).v := by
  obtain ⟨_,s,v,u⟩ := z.identify r hr
  simp only [val,profile,YLow.mean,YLow.interval,junction,add,times,rate]
  rw [z.primitive hc t hr,s,v,u]
  grind

#print axioms Matches.formula
end Short.Vol
