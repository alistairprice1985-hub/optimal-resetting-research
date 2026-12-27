import OpticPr
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Bridge
namespace Optical
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y : R} {n k j i : Nat}
  {p q : Nat → R} {u v z U V W : C R}
open Short.RI Short.Vol
def plusMode (z : C R) (l : R) (u v : C R) := (z+real l)*u+v
def minusMode (z : C R) (l : R) (u v : C R) := (z-real l)*u-v
def Matched (z : C R) (l : R) (u v q : C R) := minusMode z l u v=q*plusMode z l u v
structure Layer (L : R) (z : C R) (σ l : R → R) (F V : R → C R) : Prop where
  len : 0≤L
  pos : ∀ t,0<t → t<L → 0≤σ t ∧ 0≤l t
  slope : CP L (fun t => real (l t)) (fun t => real (σ t*(l t^2-1)))
  one : CP L F (fun t => real (-σ t)*V t)
  two : CP L V (fun t => real (σ t)*(real (2*l t)*V t-(z*z-real 1)*F t))

variable {σ l : R → R} {F V Q : R → C R}
namespace Layer
theorem plus (p : Layer L z σ l F V) (hc : CompleteUnit R) :
    CP L (fun t => plusMode z (l t) (F t) (V t))
      (fun t => real (σ t)*(real (l t)-z)*plusMode z (l t) (F t) (V t)) := by
  apply (((((CP.const hc z).plus p.slope hc).times p.one hc).plus p.two hc)).change
  intro t _ _
  unfold plusMode
  apply Bridge.ext <;> simp only [mulRe,mulIm,subRe,subIm,addRe,addIm,realRe,realIm] <;> grind
theorem minus (p : Layer L z σ l F V) (hc : CompleteUnit R) :
    CP L (fun t => minusMode z (l t) (F t) (V t))
      (fun t => real (σ t)*(real (l t)+z)*minusMode z (l t) (F t) (V t)) := by
  apply (((((CP.const hc z).minus p.slope hc).times p.one hc).minus p.two hc)).change
  intro t _ _
  unfold minusMode
  apply Bridge.ext <;> simp only [mulRe,mulIm,subRe,subIm,addRe,addIm,realRe,realIm] <;> grind
theorem transfer (p : Layer L z σ l F V) (hc : CompleteUnit R) (h : 0≤z.re)
    (e : CP L Q (fun t => real (2*σ t)*z*Q t))
    (m : Matched z (l L) (F L) (V L) (Q L)) :
    Matched z (l 0) (F 0) (V 0) (Q 0) := by
  let D := fun t => minusMode z (l t) (F t) (V t)-Q t*plusMode z (l t) (F t) (V t)
  have a : CP L D (fun t => real (σ t)*(real (l t)+z)*D t) := by
    apply ((p.minus hc).minus (e.times (p.plus hc) hc) hc).change
    intro t _ _
    unfold D
    apply Bridge.ext <;> simp only [mulRe,mulIm,subRe,subIm,addRe,addIm,realRe,realIm] <;> grind
  have b : D L=real 0 := by
    unfold D;rw [show minusMode z (l L) (F L) (V L)=_ from m]
    apply Bridge.ext <;> simp <;> grind
  have i := CP.unique (G:=fun t => real (σ t)*(real (l t)+z)) a hc p.len (by
    intro t j k
    obtain ⟨u,v⟩ := p.pos t j k
    have := mul_nonneg u (show 0≤l t+z.re by grind)
    simp only [mulRe,realRe,realIm,addRe];grind) b
  unfold D at i
  unfold Matched
  have r := congrArg C.re i
  have s := congrArg C.im i
  rw [subRe,realRe] at r
  rw [subIm,realIm] at s
  apply Bridge.ext <;> grind
end Layer
#print axioms Layer.transfer
end Optical
