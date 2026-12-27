import SwitchRobust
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

namespace Path
variable {t K L δ : R} {as bs : List R}

variable {F G J U W : FieldFn R}


namespace FitsAt
variable (g : FitsAt V (assembly ys j xs) τ H t G) (u : Slice j ys xs H τ T)
  (q : Local G t j)
include g u q

theorem tilt (p : Cube X) (v : Cube Y) (e : Y j.id≤X j.id)
    (hp : 0≤h) (near : Apart j.id X Y h) (l : 0≤r) (b : r≤4*j.a) :
    let d := X j.id-Y j.id
    let z := V X j.c r-V Y j.c r
    2000*d*bump j r-(d+h)*j.mass ≤ 10000*z ∧
    10000*z ≤ 20000*d*bump j r+(d+h)*j.mass := by
  obtain ⟨δ,d,_,a⟩ := q
  let D := X j.id-Y j.id
  have m : 0≤D := by unfold D; grind
  have n : 0≤D+h := by grind
  have c : Close X Y (D+h) := by
    intro i; by_cases f : i=j.id
    · subst i; unfold D; grind
    have := near i f; grind
  have err := a.lip X Y p v _ n c r l
  unfold Box at err
  have cap := mul_le_mul_of_nonneg_right d n
  have e1 := g.identity u p l
  have e2 := g.identity u v l
  have lip := u.localLip near hp l b
  have dn := g.denom0 u l
  have nd := g.denom1 u l b
  have rp := mul_nonneg m (bumpNN u.head.toValid l)
  have hk := mul_nonneg n (le_of_lt u.head.mp)
  have := mul_nonneg m (le_of_lt u.head.mp)
  have := mul_nonneg hp (le_of_lt u.head.mp)
  have := mul_le_mul_of_nonneg_left dn rp
  have := mul_le_mul_of_nonneg_left nd rp
  have := mul_le_mul_of_nonneg_left dn hk
  have z : 0<1+t*j.c*r := by grind
  unfold θ at e1 e2
  unfold D at *
  constructor <;> apply (mul_le_mul_iff_of_pos_right z).mp <;> grind

theorem bounds : Bounds (fun X => V X j.c) T j := by
  refine ⟨?_,?_,?_,?_⟩
  · intro X p e r l w
    have m : j.cut<r := by have := u.head.small; have := u.head.dp; have := w.1; grind
    apply g.drop u q p m (u.head.limit _ l w.2)
    have := (bumpPenalty u.head.toValid l).1
    have := mul_nonneg (le_of_lt u.head.cp) l
    unfold θ; rw [e]; grind
  · intro X p e r l b
    have := g.endValue u q p e; have := g.start u q p l b; grind
  · intro X p r l b w
    have m := le_of_lt (lt_trans u.head.dp l)
    apply g.drop u q p l b
    have := (bumpPenalty u.head.toValid m).2 w
    have := mul_le_mul_of_nonneg_right (p.amp j).2 (bumpNN u.head.toValid m)
    grind
  intro X Y p v e h hp near x y xl xw yl yu
  have dx := g.tilt u q p v e hp near xl xw.2
  have dy := g.tilt u q p v e hp near yl (by have := u.head.small; have := u.head.dp; grind)
  have dp : 0≤X j.id-Y j.id := by grind
  have := mul_le_mul_of_nonneg_left (bumpWindow u.head.toValid xl xw) dp
  have := mul_le_mul_of_nonneg_left (bumpCap u.head.toValid xl) dp
  have := mul_le_mul_of_nonneg_left (u.slopeSmall yl yu) dp
  have := mul_nonneg dp (bumpNN u.head.toValid yl)
  have := mul_nonneg dp (le_of_lt u.head.mp)
  have := mul_nonneg hp (le_of_lt u.head.mp)
  constructor
  · grind
  intro z; subst h; grind
end FitsAt

theorem localAt (g : Reg G) (p : Valid j) (l : 0<j.cut) :
    Eventually (fun t => Local G t j) := by
  obtain ⟨δ,d,h,k⟩ := Fixed.tiny2 100000 100000 p.mp (mul_pos p.cp l)
  exact (g.tiny d).map (fun _ _ q => ⟨δ,by grind,by grind,q⟩)

#print axioms FitsAt.bounds
end Path
end Switch.Design
