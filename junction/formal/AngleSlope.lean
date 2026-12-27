import TreeTheorem
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper Short.Vol Short.Green
namespace Short.Angle
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r q : R} {F P S V W x y : Jet R}
open Short.Taylor
variable {b c r L x : R} {k : Kernel L} {C S A B : R → R → R}
variable {P T V W : R → Jet R}

theorem atOrigin (u : Curve T) (v : Curve V)
    (e : ∀ t, 0 ≤ t → (T t).v=(V t).v) :
    (T 0).v=(V 0).v ∧ (T 0).d=(V 0).d := by
  have i := e 0 (le_refl _)
  have a := (u.diff.sub v.diff).well (x:=0)
    ⟨le_refl _,1,zero_lt_one,by intro t l _ _; dsimp only; rw [e t l,i]; grind⟩
  have d := (v.diff.sub u.diff).well (x:=0)
    ⟨le_refl _,1,zero_lt_one,by intro t l _ _; dsimp only; rw [e t l,i]; grind⟩
  exact ⟨i,by grind⟩

def cosine (k : Kernel L) (x : R) := coeff k.op (mono 0) x 1
def sine (k : Kernel L) (x : R) := coeff k.op (mono 1) x 1

theorem cosJet (hc : CompleteUnit R) (p : Pair k C S) (hx : Inside L x) :
    ∃ U : R → Jet R, Curve U ∧ (U 0).v=1 ∧ (U 0).d=cosine k x ∧
      ∀ r, 0 ≤ r → (U r).v=C r x := by
  obtain ⟨U,u⟩ := (p.cos.entire hx).realize hc
  exact ⟨U,u.curve,u.at0.1.trans (cosInit _ _),u.at0.2,fun _ hr =>
    identify hc p.cos p.cos hx u hr⟩

theorem sinJet (hc : CompleteUnit R) (p : Pair k C S) (hx : Inside L x) :
    ∃ U : R → Jet R, Curve U ∧ (U 0).v=x ∧ (U 0).d=sine k x ∧
      ∀ r, 0 ≤ r → (U r).v=S r x := by
  obtain ⟨U,u⟩ := (p.sin.entire hx).realize hc
  exact ⟨U,u.curve,u.at0.1.trans (sinInit _ _),u.at0.2,fun _ hr =>
    identify hc p.sin p.cos hx u hr⟩

theorem initial (hc : CompleteUnit R) {u : Kernel (1:R)} {v : Kernel c}
    (p : Path b c u v C S A B) (z : Matches b c C S B P T V W) :
    (T 0).v=1 ∧ (T 0).d=sine u 1 ∧
    (V 0).v=c ∧ (V 0).d=cosine u b*c+sine v c ∧
    (W 0).v=b*c ∧ (W 0).d=sine u b*c+b*sine v c := by
  have hb : Inside 1 b := ⟨p.first,by have := p.length; have := p.last; grind⟩
  obtain ⟨X,i,j,l,m⟩ := cosJet hc p.full hb
  obtain ⟨Y,a,d,e,f⟩ := sinJet hc p.full hb
  obtain ⟨Z,g,h,o,q⟩ := sinJet hc p.suffix (endpoint (le_of_lt p.last))
  obtain ⟨J,H,L,E,F⟩ := sinJet hc p.full (endpoint zero_le_one)
  have c1 := atOrigin z.factors.s.toCurve H (fun t hr =>
    (z.identify t hr).2.1.symm.trans (F t hr).symm)
  have c2 := atOrigin z.factors.v.toCurve (i.mul g) (by
    intro t hr
    simp only [times]
    rw [m t hr,q t hr]
    exact (z.identify t hr).2.2.1)
  have c3 := atOrigin z.factors.w.toCurve (a.mul g) (by
    intro t hr
    simp only [times]
    rw [f t hr,q t hr]
    exact (z.identify t hr).2.2.2)
  simp only [times,j,l,h,o,d,e] at c2 c3
  grind

#print axioms initial
end Short.Angle
