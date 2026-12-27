import RegForm
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper Short.Vol Short.Green
namespace Short.RI
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r s x y z t a b c e d m n L K : R} {f g u v w F G h : R → R}
structure Segment (w : R → R) (L K : R) : Prop where
  complete : CompleteUnit R
  len : 0 < L
  speed : Density L w
  upper : ∀ x, Inside L x → w x ≤ K

theorem Segment.nn (d : Segment w L K) : Nonneg L w :=
  fun x h => le_trans zero_le_one (d.speed.floor x h)

theorem Segment.bound (d : Segment w L K) : 0 < K := by
  have e : Inside L 0 := ⟨le_refl _,le_of_lt d.len⟩
  exact lt_of_lt_of_le zero_lt_one (le_trans (d.speed.floor _ e) (d.upper _ e))

namespace Segment
variable (d : Segment w L K) (x y : Test L)

noncomputable def tail : Test L :=
  ⟨fun t => J w x one L-J w x one t,
   (regularC _).sub (ofBV ((jm d.speed.variation x one).map d.complete))⟩

noncomputable def green : Test L := ⟨I (d.tail x).val,ofBV ((d.tail x).property.map d.complete)⟩

theorem tailR : (d.tail x).val L=0 := by
  change J w x one L-J w x one L=0
  grind

theorem tailL : (d.tail x).val 0=J w x one L := by
  change J w x one L-J w x one 0=_
  rw [jzero d.complete d.speed.variation (le_of_lt d.len)]
  grind

theorem tailD : Pr L (d.tail x).val (fun t => -(w t*x.val t)) := by
  have h := ((Pr.const (L:=L) d.complete (J w x one L)).minus
    (jd d.complete d.speed.variation x one) d.complete)
  apply h.eq d.complete
  · have p := (d.speed.variation.mul x.property).scale (-1)
    rw [show (fun t => -(w t*x.val t))=(fun t => (-1)*wt w x.val t) by
      funext z; unfold wt; grind]
    exact p
  intro z _
  change 0-w z*x.val z*1= -(w z*x.val z)
  grind

theorem greenL : (d.green x).val 0=0 := (d.tail x).property.zero d.complete (le_of_lt d.len)
theorem greenD : Pr L (d.green x).val (d.tail x).val := Pr.primitive (d.tail x).property d.complete

noncomputable def A (_d : Segment w L K) (x y : Test L) : R := J w x y L
noncomputable def B (d : Segment w L K) (x y : Test L) : R :=
  J (fun _ => 1) (d.tail x) (d.tail y) L

theorem formA : Form d.A :=
  whole d.complete d.speed.variation (le_of_lt d.len) d.nn

theorem formB : Form d.B := by
  have q := whole d.complete (regularC 1) (le_of_lt d.len) (fun _ _ => zero_le_one)
  exact ⟨fun x y => q.sym (d.tail x) (d.tail y),fun x => q.nonneg (d.tail x),
    fun x y => q.quad (d.tail x) (d.tail y)⟩

theorem greenA : d.A (d.green x) y=d.B x y := by
  have l := jd d.complete d.speed.variation (d.green x) y
  have r := jd d.complete (regularC 1) (d.tail x) (d.tail y)
  have v := (d.greenD x).product (d.tailD y) d.complete
  have k := r.minus l d.complete
  have h := v.eq d.complete k.ok (by
      intro z _
      unfold flux mult
      grind)
  have t := h.eqn L (endpoint (le_of_lt d.len))
  have p := k.eqn L (endpoint (le_of_lt d.len))
  rw [d.greenL,d.tailR] at t
  rw [jzero d.complete d.speed.variation (le_of_lt d.len),
    jzero d.complete (regularC 1) (le_of_lt d.len)] at p
  unfold A B
  grind

noncomputable def mass (_d : Segment w L K) : R := I w L

theorem oneA : d.A one one=d.mass := by
  unfold A mass
  rw [massIdentity]

theorem massBounds : L ≤ d.mass ∧ d.mass ≤ L*K := by
  have z := d.speed.variation.zero d.complete (le_of_lt d.len)
  have q := (Pr.primitive d.speed.variation d.complete).increment d.complete (le_refl _) (le_of_lt d.len) (le_refl _)
    (fun t l h => ⟨d.speed.floor t ⟨l,h⟩,d.upper t ⟨l,h⟩⟩)
  unfold mass
  grind

theorem massPositive : 0 < d.mass := lt_of_lt_of_le d.len d.massBounds.1

#print axioms greenA
end Segment

end Short.RI
