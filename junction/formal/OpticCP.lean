import OpticSignal
import OpticEnergy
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
variable {F G f g : R → C R}
namespace CP
theorem restrict (p : CP L F f) (h : a≤L) : CP a F f := by
  obtain ⟨x,y,m,n,i⟩ := p
  exact ⟨_,_,m.restrict h,n.restrict h,fun t l j => i t l (lt_of_lt_of_le j h)⟩
theorem shift (p : CP L F f) (hc : CompleteUnit R) (i : 0≤a) (j : a+b≤L) :
    CP b (fun t => F (a+t)) (fun t => f (a+t)) := by
  obtain ⟨x,y,m,n,r⟩ := p
  exact ⟨_,_,m.shift hc i j,n.shift hc i j,fun t l h => r (a+t) (by grind) (by grind)⟩
theorem flat (p : CP L F f) (hc : CompleteUnit R) (l : 0≤L)
    (j : ∀ x,0<x → x<L → f x=real 0) : F L=F 0 := by
  obtain ⟨x,y,m,n,r⟩ := p
  apply Bridge.ext
  · have z := m.delta (Pr.const hc 0) hc (le_refl _) l (le_refl _) (by
      intro t i k
      rw [←(r t i k).1,j _ i k,realRe])
    grind
  have z := n.delta (Pr.const hc 0) hc (le_refl _) l (le_refl _) (by
    intro t i k
    rw [←(r t i k).2,j _ i k,realIm])
  grind
end CP
structure Ode (z : C R) (B : R) (w : R → R) (L : R) (F G : R → C R) : Prop where
  first : CP L F G
  second : CP L G (fun x => (z*z-real 1)*real (w x*B⁻¹)*F x)
variable {w w' : R → R}
theorem Ode.terminal (p : Ode z B w L F G) (q : Ode z B w' L f g)
    (hc : CompleteUnit R) (len : 0≤L) (eq : ∀ t,0<t → t<L → w t=w' t)
    (a : G L=real 0) (b : g L=real 0) (j : f 0=real 1) : G 0=g 0*F 0 := by
  have s := ((p.second.times q.first hc).minus (q.second.times p.first hc) hc).flat hc len (by
    intro x i k
    rw [eq x i k]
    apply Bridge.ext <;> simp <;> grind)
  rw [a,b,j] at s
  have u := congrArg C.re s
  have v := congrArg C.im s
  simp only [mulRe,mulIm,subRe,subIm,realRe,realIm] at u v
  apply Bridge.ext <;> simp <;> grind
theorem Ode.tail (hc : CompleteUnit R) (p : Ode z B w L F G) (l : 0≤L) (h : 0<B)
    (eq : ∀ t,0<t → t<L → w t=B*1024) (a : G L=real 0) (j : F 0=real 1) :
    Tail L z (fun t => (F t).re) (fun t => (F t).im) (fun t => (G t).re) (fun t => (G t).im) := by
  obtain ⟨u,v,p1,p2,e⟩ := p.first
  obtain ⟨x,y,q1,q2,m⟩ := p.second
  have re (t : R) (i : 0<t) (k : t<L) := (e t i k).1
  have im (t : R) (i : 0<t) (k : t<L) := (e t i k).2
  refine ⟨l,?_,?_,⟨x,y,q1,q2,?_⟩,by rw [j];exact ⟨rfl,rfl⟩,by rw [a];exact ⟨rfl,rfl⟩⟩
  · have b := q1.reg hc
    refine ⟨b,?_⟩
    intro t ht
    have y := p1.delta (Pr.primitive b hc) hc (le_refl _) ht.1 ht.2
      (fun s i k => (re _ i (lt_of_lt_of_le k ht.2)).symm)
    rw [b.zero hc l] at y;grind
  · have b := q2.reg hc
    refine ⟨b,?_⟩
    intro t ht
    have y := p2.delta (Pr.primitive b hc) hc (le_refl _) ht.1 ht.2
      (fun s i k => (im _ i (lt_of_lt_of_le k ht.2)).symm)
    rw [b.zero hc l] at y;grind
  intro t i k
  obtain ⟨r,s⟩ := m t i k
  refine ⟨1024,by grind,?_⟩
  dsimp only at r s
  rw [←r,←s,eq _ i k,show B*1024*B⁻¹=1024*(B*B⁻¹) by grind,Field.mul_inv_cancel (by grind)]
  simp only [mulRe,mulIm,subRe,subIm,realRe,realIm];grind
#print axioms Ode.tail
end Optical
