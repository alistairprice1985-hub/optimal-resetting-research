import ArborCertified
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short.Vol Short.RI
open Arbor Short.Taylor YLow
namespace Prism
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}
variable {N i j : Nat} {L M X Y E W α β : R}
variable {F G f g u h ρ : R → R}

variable {w₀ w₁ w₂ : R → R} {m : Nat → R → R}
variable {U V P Q : R → Jet R} {j₀ j₁ : Jet R}
variable {α₀ : Nat → R}

theorem der (p : Short.D f g) : Moments.Der f g := by
  intro x h
  obtain ⟨d,r,v,j,k⟩ := p.jet x (le_of_lt h)
  obtain ⟨a,l,z,t⟩ := smaller r h
  exact ⟨a,l,v,j,fun y u w => k y (by grind) (by grind) (by grind)⟩

theorem derOf {v : R → R} (p : Moments.Der f g)
    (q : ∀ x, 0<x → u x=f x) (k : ∀ x, 0<x → v x=g x) :
    Moments.Der u v := by
  intro x h
  obtain ⟨d,r,w,j,t⟩ := p x h
  obtain ⟨a,l,z,i⟩ := smaller r h
  refine ⟨a,l,w,j,?_⟩
  intro y e b
  rw [q _ (by grind),q x h,k x h,t y (by grind) (by grind)]

structure JetCurve (U : R → Jet R) : Prop where
  first : Moments.Der (fun t => (U t).v) (fun t => (U t).d)
  second : Moments.Der (fun t => (U t).d) (fun t => (U t).dd)

theorem curve (h : Short.Curve U) : JetCurve U := ⟨der h.1,der h.2⟩

theorem JetCurve.add (p : JetCurve U) (q : JetCurve V) :
    JetCurve (fun x => YLow.add (U x) (V x)) :=
  ⟨p.first.add q.first,p.second.add q.second⟩

theorem JetCurve.mul (p : JetCurve U) (q : JetCurve V) :
    JetCurve (fun x => times (U x) (V x)) := by
  refine ⟨p.first.mul q.first,?_⟩
  apply ((p.second.mul q.first).add (p.first.mul q.second)).eq
  intro x
  dsimp only [times]
  grind

theorem JetCurve.agree (p : JetCurve U) (q : JetCurve V)
    (l : ∀ t, 0<t → (U t).v=(V t).v) (hs : 0<s) : U s=V s := by
  have k : ∀ t, 0<t → (U t).d=(V t).d := fun _ t => p.first.unique q.first l t
  have i : (U s).dd=(V s).dd := p.second.unique q.second k hs
  have e := k s hs
  have v := l s hs
  generalize U s=x at i e v ⊢
  generalize V s=y at i e v ⊢
  cases x; cases y; grind

theorem curveJet (h : Moments.Ladder m 2) : JetCurve (Bridge.jet m) := by
  refine ⟨(h 0 (by omega)).eq ?_,?_⟩
  · intro x
    simp only [Bridge.jet,Semiring.natCast_succ,Semiring.natCast_zero]
    grind
  have p := (Moments.Der.const (-1:R)).mul (h 1 (by omega))
  apply derOf p
  · intro x _
    unfold Bridge.jet
    dsimp; grind
  intro x _
  simp only [Bridge.jet,Semiring.natCast_succ,Semiring.natCast_zero]
  grind

#print axioms curveJet

end Prism
