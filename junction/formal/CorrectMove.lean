import CorrectStripe
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm YLow
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
open Short.RI Short.Vol
namespace Barrier
variable {r y z t x l k K L a b : R} {w f g F : R → R}
variable {v : R → R} {s : Segment w L K} {t : Segment v L K}
theorem formula (m : Solver s) (n : Solver t) (h : 0≤r) :
    ∃ f, Reg L f ∧ (∀ x, Inside L x → 0≤f x ∧ f x≤1) ∧
      n.model.rho r-m.model.rho r=I (wt v f) L-I (wt w f) L := by
  have hc := s.complete
  by_cases z : r=0
  · subst r
    have e : n.model.rho 0=t.mass := n.atZero
    have d : m.model.rho 0=s.mass := m.atZero
    refine ⟨_,regularC 1,fun _ _ => ⟨zero_le_one,le_refl _⟩,?_⟩
    rw [e,d,show wt v (fun _ => 1)=v by funext x;unfold wt;grind,show wt w (fun _ => 1)=w by funext x;unfold wt;grind];rfl
  obtain ⟨g,i,a,b,j⟩ := m.traces h
  obtain ⟨u,k,c,d,p⟩ := n.traces h
  have mi : Trace w L K r (m.f r).val g := ⟨s,h,i,a,b⟩
  have ni : Trace v L K r (n.f r).val u := ⟨t,h,k,c,d⟩
  let f := fun y => (m.f r).val y*(n.f r).val y
  have ok : Reg L f := (m.f r).property.mul (n.f r).property
  refine ⟨f,ok,?_,?_⟩
  · intro x e
    have l := mi.positive e
    have y := ni.positive e
    have q := YLow.product l y (mi.down (le_refl _) e.1 e.2) (ni.down (le_refl _) e.1 e.2)
    rw [a,c] at q
    exact ⟨mul_nonneg l y,by unfold f;grind⟩
  obtain ⟨P,m1,m2⟩ := i.second
  obtain ⟨Q,n1,n2⟩ := k.second
  have v0 := t.speed.variation.mul ok
  have w0 := s.speed.variation.mul ok
  have y := ((i.first.product n1 hc).minus (k.first.product m1 hc) hc).eq hc
    ((v0.sub w0).scale r) (by
      intro x e;unfold wt flux;rw [m2 x e,n2 x e];unfold f;grind)
  have e := endpoint (le_of_lt s.len)
  have l := y.eqn L e
  rw [a,b,c,d,(v0.sub w0).scaleI hc r e,v0.subI w0 hc e] at l
  have h0 : 0<r := by grind
  have j0 : g 0= -(r*m.model.rho r) := by grind
  have p0 : u 0= -(r*n.model.rho r) := by grind
  rw [j0,p0] at l
  exact le_antisymm (YLow.cancel h0 (by grind)) (YLow.cancel h0 (by grind))

theorem integralLip (hc : CompleteUnit R) (p : Reg L f) (q : ∀ x, Inside L x → 0≤f x ∧ f x≤1)
    (ha : Inside L a) (hb : Inside L b) (l : -k≤b-a) (u : b-a≤k) :
    -k≤I f b-I f a ∧ I f b-I f a≤k := by
  have y := Pr.primitive p hc
  by_cases e : a≤b
  · have := y.increment hc ha.1 e hb.2 (fun x i j => q x ⟨le_trans ha.1 i,le_trans j hb.2⟩)
    grind
  have := y.increment hc hb.1 (show b≤a by grind) ha.2
    (fun x i j => q x ⟨le_trans hb.1 i,le_trans j ha.2⟩)
  grind

theorem move {u v : R} {p : Segment (layer a b K) L K} {q : Segment (layer u v K) L K}
    (m : Solver p) (n : Solver q) (h : 0≤r) (hk : 1≤K)
    (ha : Inside L a) (hb : Inside L b) (hu : Inside L u) (hv : Inside L v)
    (i : -k≤u-a ∧ u-a≤k) (j : -k≤v-b ∧ v-b≤k) :
    -((2*(K-1))*k)≤n.model.rho r-m.model.rho r ∧
      n.model.rho r-m.model.rho r≤(2*(K-1))*k := by
  obtain ⟨f,l,z,e⟩ := formula m n h
  rw [layerIntegral p.complete hu hv l K,layerIntegral p.complete ha hb l K] at e
  have x := integralLip p.complete l z ha hu i.1 i.2
  have y := integralLip p.complete l z hb hv j.1 j.2
  have g : 0≤K-1 := by grind
  have := mul_le_mul_of_nonneg_left x.1 g
  have := mul_le_mul_of_nonneg_left x.2 g
  have := mul_le_mul_of_nonneg_left y.1 g
  have := mul_le_mul_of_nonneg_left y.2 g
  grind
#print axioms move
end Barrier
end Correct
