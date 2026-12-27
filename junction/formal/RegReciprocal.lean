import ArborInverse
import RegSign
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper Short.Vol Short.Green
namespace Short.RI
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r s x y z t a b c e d m n L K : R} {f g u v w F G h : R → R}

theorem reciprocalD (p : D f g) (q : ∀ x, 0 ≤ x → 0 < f x) :
    D (fun x => (f x)⁻¹) (fun x => -g x*(f x)⁻¹*(f x)⁻¹) := by
  classical
  apply D.ofJet
  intro x hx
  obtain ⟨d,u,v,j,e⟩ := p.jet x hx
  have m := q x hx
  let a : Fn R := fun i t => g x+t*v i t
  have k : Bdd a := (Bdd.const (g x)).add (Bdd.rate.mul j)
  obtain ⟨s,K,l,h,o⟩ := localBound p hx
  obtain ⟨δ,δp,r,w⟩ := smaller l (mul_pos m (inv_pos_iff.mpr (show 0<2*K by grind)))
  obtain ⟨ε,y,b,z⟩ := smaller δp u
  have c := (lt_mul_inv_iff_mul_lt _ _ (show 0<2*K by grind)).mp w
  let J : Fn R := fun _ t => if -δ<t ∧ t<δ ∧ 0 ≤ x+t then (f (x+t))⁻¹ else 0
  have v1 : Bdd J := by
    have pos := mul_pos (show (0:R)<2 by grind) (inv_pos_iff.mpr m)
    refine ⟨_,pos,?_⟩
    intro _ t _ _ _ _
    unfold J
    split
    · next hn =>
      obtain ⟨p₁,p₂,p₃⟩ := hn
      have := o δ (le_of_lt δp) r (x+t) p₃ (by grind) (by grind)
      have u1 : f x<2*f (x+t) := by grind
      have g1 := q _ p₃
      have w1 := inv_pos_iff.mpr g1
      have w2 := mul_lt_mul_of_pos_right u1 w1
      have := Field.mul_inv_cancel (show f (x+t)≠0 by grind)
      have := Field.mul_inv_cancel (show f x≠0 by grind)
      exact ⟨by grind,(mul_le_mul_iff_of_pos_left m).mp (by grind)⟩
    grind
  have h1 := Bdd.const (f x)⁻¹
  refine ⟨ε,y,_,(((((k.mul k).mul h1).mul h1).mul v1).add ((j.mul h1).mul h1).neg),?_⟩
  intro t t1 t2 t3
  dsimp only [J,a]
  rw [if_pos (show -δ<t ∧ t<δ ∧ 0 ≤ x+t from ⟨by grind,by grind,t3⟩)]
  have el := Arbor.reciprocalIdentity m (q _ t3) (e t (by grind) (by grind) t3)
  grind

noncomputable def reciprocal (X : R → Jet R) := fun x =>
  let f := (X x).v
  let g := (X x).d
  let h := (X x).dd
  let v := -g*f⁻¹*f⁻¹
  (⟨f⁻¹,v,(-h*f⁻¹+ -g*v)*f⁻¹+(-g*f⁻¹)*v⟩ : Jet R)

theorem reciprocalCurve {X : R → Jet R} (p : Curve X) (q : ∀ x, 0 ≤ x → 0 < (X x).v) :
    Curve (reciprocal X) := by
  have i := reciprocalD p.diff q
  have t := (((D.const (-1)).mul p.twice).mul i).mul i
  have e : (fun x => (-1)*(X x).d*(X x).v⁻¹*(X x).v⁻¹)=
      (fun x => (reciprocal X x).d) := by funext x; unfold reciprocal; dsimp only; grind
  rw [e] at t
  refine ⟨i,t.eq ?_⟩
  intro x _
  unfold reciprocal
  dsimp only
  grind

theorem Solver.reciprocalCurve {d : Segment w L K} (p : Solver d) :
    Curve (reciprocal p.model.X) :=
  RI.reciprocalCurve p.model.smooth (fun _ i => p.rhoPositive i)

#print axioms Solver.reciprocalCurve

end Short.RI
