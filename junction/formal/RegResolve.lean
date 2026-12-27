import RegSolve
import RegNorm
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper Short.Vol Short.Green
namespace Short.RI
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r s x y z t a b c e d m n L K : R} {f g u v w F G h : R → R}

theorem Reg.wtLin (p : Reg L w) (q : Reg L f) (v : Reg L g)
    (hc : CompleteUnit R) (s : R) (hx : Inside L x) :
    I (wt w (fun t => f t+s*g t)) x=I (wt w f) x+s*I (wt w g) x := by
  rw [show wt w (fun t => f t+s*g t)=(fun t => wt w f t+s*wt w g t) by
    funext t; unfold wt; grind]
  exact (p.mul q).linI (p.mul v) hc s hx

namespace Segment
variable (p : Segment w L K) (X Y : Test L)
theorem greenVal (hx : Inside L x) :
    (p.green X).val x=I (wt w X.val) L*x-I (I (wt w X.val)) x := by
  change I (fun t => J w X one L-J w X one t) x=_
  rw [oneDot]
  have q := ofBV ((p.speed.variation.mul X.property).map p.complete)
  rw [(regularC _).subI q p.complete hx,lineI p.complete _ hx]

def Strong (r : R) (x y : Test L) :=
  ∀ t, Inside L t → x.val t+r*(p.green x).val t=y.val t

theorem existsStrong (hr : 0 ≤ r) : ∃ X, p.Strong r X Y := by
  have hc := p.complete
  have hl := le_of_lt p.len
  have h := endpoint hl
  have k := p.speed.variation
  obtain ⟨U,j,a⟩ := signed hc hl p.speed hr Y.property
  have met : Box L K w := fun _ hy => ⟨p.nn _ hy,p.upper _ hy⟩
  have start : Inside L 0 := ⟨le_refl _,hl⟩
  obtain ⟨S,M,q,z,v⟩ := boundedSolve hc hl met
    (le_trans (p.speed.floor _ start) (p.upper _ start)) (le_refl _) zero_le_one hr
  let n := I (wt w U) L
  let V := I (wt w S) L
  have vp : 0 ≤ V := (((met.mul q).map hc) _ h).1
  have jv : 0 < 1+r*V := by have := mul_nonneg hr vp; grind
  let t := (-r*n)*(1+r*V)⁻¹
  have e : t*(1+r*V) = -r*n := by
    unfold t
    rw [Semiring.mul_assoc,Field.inv_mul_cancel (by grind),Semiring.mul_one]
  have sz := ofBV z
  let x : Test L := ⟨_,j.add (sz.scale t)⟩
  refine ⟨x,?_⟩
  intro b hb
  rw [p.greenVal x hb]
  have vv := v b hb
  have aa := a b hb
  change U b+t*S b+r*(I (wt w (fun y => U y+t*S y)) L*b-
    I (I (wt w (fun y => U y+t*S y))) b)=_
  rw [k.wtLin j sz hc t h,k.linDouble j sz hc t hb]
  unfold drive at aa
  unfold phi at vv
  unfold V n at e
  have := congrArg (fun k => k*b) e
  grind

theorem weak (h : p.Strong r X Y) (Z : Test L) :
    p.A X Z+r*p.B X Z=p.A Y Z := by
  have k := p.speed.variation
  have s := (regOp p.complete L).linear (f:=mult w Y Z) (g:=mult w X Z)
    (h:=mult w (p.green X) Z) (t:=r) (jm k _ _) (jm k _ _) (jm k _ _)
    (by
      intro t ht
      unfold mult
      rw [←h t ht]
      grind) L (endpoint (le_of_lt p.len))
  rw [←p.greenA]
  exact s.symm

#print axioms existsStrong
#print axioms weak
end Segment
end Short.RI
