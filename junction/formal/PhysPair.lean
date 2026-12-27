import PhysForm
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper Short.Vol Short.Green
namespace Short.Phys
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r s t a b m L K : R} {f g u v w : R → R}

namespace Segment
variable (d : Segment w L K) (x y : Test R)

noncomputable def tail : Test R :=
  ⟨fun t => J w x one L-J w x one t,
   minus (regularC _) (prim d.complete (jm d.speed.regular x one))⟩

noncomputable def green : Test R := ⟨I (d.tail x).val,prim d.complete (d.tail x).property⟩

theorem tailR : (d.tail x).val L=0 := by
  change J w x one L-J w x one L=0
  grind

theorem tailL : (d.tail x).val 0=J w x one L := by
  change J w x one L-J w x one 0=_
  rw [jzero d.complete d.speed.regular]
  grind

theorem tailD : D (d.tail x).val (fun t => -(w t*x.val t)) := by
  apply ((D.const (J w x one L)).sub (jd d.complete d.speed.regular x one)).eq
  intro t _
  change 0-w t*x.val t*1= -(w t*x.val t)
  grind

theorem greenL : (d.green x).val 0=0 := (ftc d.complete (d.tail x).property).1
theorem greenD : D (d.green x).val (d.tail x).val := (ftc d.complete (d.tail x).property).2

noncomputable def A (_d : Segment w L K) (x y : Test R) : R := J w x y L
noncomputable def B (d : Segment w L K) (x y : Test R) : R :=
  J (fun _ => 1) (d.tail x) (d.tail y) L

theorem formA : Form d.A :=
  whole d.complete d.speed.regular (le_of_lt d.len) d.nn

theorem formB : Form d.B := by
  have q := whole d.complete (regularC 1) (le_of_lt d.len) (fun _ _ => zero_le_one)
  exact ⟨fun x y => q.sym (d.tail x) (d.tail y),fun x => q.nonneg (d.tail x),
    fun x y => q.quad (d.tail x) (d.tail y)⟩

theorem greenA : d.A (d.green x) y=d.B x y := by
  have l := jd d.complete d.speed.regular (d.green x) y
  have r := jd d.complete (regularC 1) (d.tail x) (d.tail y)
  have t := delta d.complete ((d.greenD x).mul (d.tailD y)) (r.sub l)
    (le_refl 0) (le_of_lt d.len) (by
      intro z _ _
      unfold mult
      grind)
  rw [d.greenL,d.tailR,jzero d.complete d.speed.regular,jzero d.complete (regularC 1)] at t
  unfold A B
  grind

noncomputable def mass (_d : Segment w L K) : R := I w L

theorem oneA : d.A one one=d.mass := by
  unfold A mass
  rw [massIdentity]

theorem massBounds : L ≤ d.mass ∧ d.mass ≤ L*K := by
  obtain ⟨z,e⟩ := ftc d.complete d.speed.regular
  have q := sandwich d.complete e (le_refl _) (le_of_lt d.len)
    (fun t l h => ⟨d.speed.floor t ⟨l,h⟩,d.upper t ⟨l,h⟩⟩)
  unfold mass
  grind

theorem massPositive : 0 < d.mass := lt_of_lt_of_le d.len d.massBounds.1

#print axioms greenA
end Segment
end Short.Phys
