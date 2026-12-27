import SwitchCurve
import SwitchDetailed
import SwitchScaling
import SwitchStable
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered Critical
namespace Switch.Design
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b x y c e : R} {n k d : Nat}
open FirstStep
variable {X Y : Nat → R} {is : List Nat} {i : Nat} {r s h m : R}
variable {B D τ H : R} {S T : R → Prop} {z : Bool}
variable {j : Site R} {xs ys us : List (Site R)}
variable {V : (Nat → R) → R → R → R} {A E : R → R}

open Transient Degree
variable {u : R}

namespace Path
variable {t K L δ : R} {as bs : List R}

variable {F G J U W : FieldFn R}

variable {κ : R} {p q : Nat → R}

variable {w : Law R} {f : (Nat → R) → R → R}


def gauge (t : R) (Y : FieldFn R) (X : Nat → R) (c r : R) :=
  (Y t X r-c*r)/(1+t*c*r)

noncomputable def realCost (as : List R) (t : R) (p : Nat → R) :=
  FiniteChain.withDelay (Transient.fixed (generator as t)) (ks as.length) (fun i _ => p i) 0

variable {Z : FieldFn R}

theorem meanPos (b : Biased as t) (v : Positive as p) (l : 0≤r) :
    0<mean as p t r :=
  ((b.physical v).uniqueMean (distinct _) v.norm l).1

theorem scaledPhysical (b : Biased as t) (v : Positive as p) :
    FiniteChain.Physical (Transient.fixed (generator as t)) (ks as.length)
      (fun i _ => p i) 0 := physicalSpeed b.l (b.physical v)

theorem actual (b : Biased as t) (v : Positive as p) (c : R) (l : 0≤r) :
    t*realCost as t p c (t*r)=(1+t*c*r)*mean as p t r := by
  have e := priceSpeed b.l (b.physical v) (distinct _) v.norm c l
  rw [FiniteChain.withDelay_eq (h:=t*c)] at e
  refine e.trans ?_
  rw [show r*(t*c)=t*c*r by grind]
  rfl

theorem gaugeP (a : 0<t) (b : 0<c) (l : 0≤r) : 0<1+t*c*r := by
  have := mul_nonneg (le_of_lt (mul_pos a b)) l; grind

theorem gaugeEq (a : 0<t) (b : 0<c) (l : 0≤r) :
    gauge t Z X c r*(1+t*c*r)=Z t X r-c*r := denom (gaugeP a b l)

theorem gaugeAct (b : Biased as t) (v : Positive as p) (cp : 0<c) (l : 0≤r)
    (id : (1+t*Z t X r)*mean as p t r=mean as p t 0) :
    0<t*realCost as t p c (t*r) ∧
    (1+t*gauge t Z X c r)*(t*realCost as t p c (t*r))=mean as p t 0 := by
  rw [actual b v c l]
  refine ⟨mul_pos (gaugeP b.l cp l) (meanPos b v l),?_⟩
  have := congrArg (·*(t*mean as p t r)) (gaugeEq (Z:=Z) (X:=X) b.l cp l)
  grind

namespace Curve
variable (g : Curve κ as p w f G Z t)
include g

theorem rev (v : Cube X) : Reverses (gauge t Z X)
    (fun c r => realCost (full κ as) t (blend p w t X) c (t*r)) := by
  intro c l x y a b
  have i := gaugeAct g.bias (g.launch X v) l a (g.ratio X v x a)
  have j := gaugeAct g.bias (g.launch X v) l b (g.ratio X v y b)
  exact (reversed g.bias.l (meanPos g.bias (g.launch X v) (le_refl _))
    i.1 j.1 i.2 j.2).trans (mul_le_mul_iff_of_pos_left g.bias.l)

theorem compact (hc : CompleteUnit R) (cp : 0<c) :
    Compact (fun X => gauge t Z X c) := by
  intro X v a b l h
  have m := g.launch X v
  obtain ⟨x,y,u,q⟩ := compactGeneral hc (fun _ _ => Good.const _) (fun _ => Good.const _)
    (distinct _) m.norm (scaledPhysical g.bias m) g.bias.l cp l h
  exact ⟨x,y,u,fun r r0 r1 => (g.rev v _ cp r x (le_trans l r0) (le_trans l y)).mpr (q r r0 r1)⟩

theorem gaugeZero (v : Cube X) (cp : 0<c) : gauge t Z X c 0=0 := by
  have m := meanPos g.bias (g.launch X v) (le_refl _)
  have e := g.ratio X v 0 (le_refl _)
  have l := g.bias.l
  have z := cancelR (mul_pos l m) (show Z t X 0*(t*mean (full κ as) (blend p w t X) t 0)=
      0*(t*mean (full κ as) (blend p w t X) t 0) by grind)
  have := gaugeEq (Z:=Z) (X:=X) l cp (le_refl _)
  grind
end Curve

theorem fitsCurve (g : Curve κ as p w (peak xs τ H) G Z t) (tp : 0<τ) (top : t≤1) :
    FitsAt (gauge t Z) xs τ H t G := by
  refine ⟨g.bias.l,top,tp,fun _ v _ l => g.gaugeZero v l,?_⟩
  intro X v c cp r l
  rw [gaugeEq g.bias.l cp l,g.value X v r l]
  have e : peak xs τ H X 0=0 := by
    unfold peak wave
    rw [vanish _ _ (by intro i _; unfold bump; simp only [Field.div_eq_mul_inv]; grind)]
    unfold lost; simp only [Field.div_eq_mul_inv]; grind
  rw [e]; grind

#print axioms Curve.rev
#print axioms fitsCurve
end Path
end Switch.Design
