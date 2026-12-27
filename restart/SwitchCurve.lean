import SwitchFirstOrder
import SwitchRatio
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


structure Curve (κ : R) (as : List R) (p : Nat → R) (w : Law R)
    (f : (Nat → R) → R → R) (G Y : FieldFn R) (t : R) : Prop where
  launch : ∀ X, Cube X → Positive (full κ as) (blend p w t X)
  bias : Biased (full κ as) t
  value : ∀ X, Cube X → ∀ r, 0≤r → Y t X r=f X r-f X 0+t*G t X r
  ratio : ∀ X, Cube X → ∀ r, 0≤r →
    (1+t*Y t X r)*mean (full κ as) (blend p w t X) t r=mean (full κ as) (blend p w t X) t 0

theorem curve (k : 0<κ) (v : Faster κ as) (h : Tangent κ as f) :
    ∃ p w G Y, Reg G ∧ Eventually (Curve κ as p w f G Y) := by
  obtain ⟨p,w,A,B,D,pos,e⟩ := first k v h
  obtain ⟨C,Y,G,g,u⟩ := doubleRatio e.a e.b e.d
  refine ⟨p,w,G,Y,g,((pos.and u).and e.b.one).map ?_⟩
  rintro t l ⟨⟨b,q⟩,a⟩
  have bi : Biased (full κ as) t := ⟨(v.positive k).fullList k,l⟩
  refine ⟨b,bi,?_,?_⟩
  · intro X m r rp
    have := (q X m r rp).2.2
    have := (e.eq t X r rp).2.2
    have := (e.eq t X 0 (le_refl _)).2.2
    grind
  intro X m r rp
  have id (x : R) (xp : 0≤x) :
      (1+t*C t X x)*(κ*mean (full κ as) (blend p w t X) t x)=1 := by
    obtain ⟨h1,h2,_⟩ := e.eq t X x xp
    have := a X m x xp
    exact reduceRatio (prodPos (v.positive k) xp) (by grind) h1 h2
      (momentEq bi (b _ m) xp) (q X m x xp).1
  exact normalizeRatio k (id r rp) (id 0 (le_refl _)) (q X m r rp).2.1

#print axioms curve
end Path
end Switch.Design
