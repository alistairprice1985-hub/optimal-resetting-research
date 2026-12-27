import RegDelta
import OpticProfile
import SwitchBMDiff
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
variable {f F E : R → R}
theorem expInt (hc : CompleteUnit R) (e : Switch.BM.Exponential E)
    (p : Pr L F f) (b : ∀ x,Inside L x → 0≤f x) :
    Pr L (fun t => E (F t)) (fun t => E (F t)*f t) := by
  obtain ⟨K,pos,k⟩ := p.ok.bound
  have inc (a c : R) (l : 0≤a) (m : a≤c) (u : c≤L) : E (F a)≤E (F c) :=
    e.mono (rise hc p l m u (fun t i j => b t ⟨le_trans l i,le_trans j u⟩))
  have h : Reg L (fun t => E (F t)*f t) := (ofBV (BV.mono (f:=fun t => E (F t)) inc)).mul p.ok
  let J := I (fun t => E (F t)*f t)
  have q : Pr L J (fun t => E (F t)*f t) := Pr.primitive h hc
  refine ⟨h,?_⟩
  intro x hx
  have r (a c : R) (i : 0≤a) (j : a≤c) (u : c≤x) :
      K*E (F a)≤K*E (F c) ∧
      (E (F a)-J a)-(E (F c)-J c)≤(c-a)*(K*E (F c)-K*E (F a)) ∧
      (J a-E (F a))-(J c-E (F c))≤(c-a)*(K*E (F c)-K*E (F a)) := by
    have y := le_trans u hx.2
    have o := inc a c i j y
    have t := ((p.scale hc (E (F a))).compare q hc i j y (by
      intro v s z
      exact mul_le_mul_of_nonneg_right (inc a v i s (le_trans z y)) (b _ ⟨le_trans i s,le_trans z y⟩)))
    have w := (q.compare (p.scale hc (E (F c))) hc i j y (by
      intro v s z
      exact mul_le_mul_of_nonneg_right (inc v c (le_trans i s) z y) (b _ ⟨le_trans i s,le_trans z y⟩)))
    have d := mul_le_mul_of_nonneg_left (e.lower (F c-F a)) (le_of_lt (e.pos (F a)))
    have g := mul_le_mul_of_nonneg_left (e.lower (F a-F c)) (le_of_lt (e.pos (F c)))
    rw [←e.add,show F a+(F c-F a)=F c by grind] at d
    rw [←e.add,show F c+(F a-F c)=F a by grind] at g
    have l := (p.lip hc k i j y).2
    have := mul_le_mul_of_nonneg_right l (show 0≤E (F c)-E (F a) by grind)
    exact ⟨mul_le_mul_of_nonneg_left o (le_of_lt pos),by grind,by grind⟩
  have l := patchVariation (g:=fun t => E (F t)-J t) (F:=fun t => K*E (F t)) hc hx.1
    (fun a c i j u => (r a c i j u).1) (fun a c i j u => (r a c i j u).2.1)
  have w := patchVariation (g:=fun t => J t-E (F t)) (F:=fun t => K*E (F t)) hc hx.1
    (fun a c i j u => (r a c i j u).1) (fun a c i j u => (r a c i j u).2.2)
  have z : J 0=0 := h.zero hc (le_trans hx.1 hx.2)
  change E (F x)=E (F 0)+J x
  grind
#print axioms expInt
end Optical
