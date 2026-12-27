import BridgeSeries
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Moments
namespace Bridge
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}
variable [Euclidean R] {u q U V : C R} {f g : Nat → C R}

namespace Pole
def quot (a b : C R) : C R :=
  ⟨(a.re*b.re+a.im*b.im)*(sqn b)⁻¹,(a.im*b.re-a.re*b.im)*(sqn b)⁻¹⟩

theorem times (l : 0<mag q) (x : C R) : quot x q*q=x := by
  have t := mul_pos l l
  have p : 0<sqn q := by
    unfold sqn; rw [←magSq]; grind
  have w : (sqn q)⁻¹*(q.re^2+q.im^2)=1 :=
    Field.inv_mul_cancel (by grind : sqn q≠0)
  have := congrArg (fun s => x.re*s) w
  have := congrArg (fun s => x.im*s) w
  apply ext <;> simp [quot] <;> grind

theorem cancel (l : 0<mag q) (h : U*q=V*q) : U=V := by
  have a : U=U*q*quot (real 1) q := by
    rw [show U*q*quot (real 1) q=U*(quot (real 1) q*q) by apply ext <;> simp <;> grind,times l]
    apply ext <;> simp <;> grind
  rw [a,h,show V*q*quot (real 1) q=V*(quot (real 1) q*q) by apply ext <;> simp <;> grind,times l]
  apply ext <;> simp <;> grind

theorem diffOne (a : C R) (x : R) (p : 0<mag (real x+u)) (q : 0<mag (real x+U)) :
    quot a (real x+U)=quot a (real x+u)+(U-u)*quot (real 0-quot a (real x+u)) (real x+U) := by
  apply cancel q
  rw [times q,
    show ∀ v w : C R, (v+(U-u)*w)*(real x+U)=v*(real x+u)+(U-u)*(v+w*(real x+U)) by
      intro v w; apply ext <;> simp <;> grind,times p,times q]
  apply ext <;> simp <;> grind

theorem diffTwo (a : C R) (x : R) (p : 0<mag (real x+u)) (q : 0<mag (real x+U)) :
    let h := quot a (real x+u)
    let k := quot a (real x+U)
    quot k (real x+U) = quot h (real x+u)+(U-u)*(
      quot (real 0-quot h (real x+u)) (real x+U)+quot (quot (real 0-h) (real x+U)) (real x+U)) := by
  intro h k
  rw [show ∀ v w z : C R, v+(U-u)*(w+z)=v+(U-u)*w+(U-u)*z by
    intro v w z; apply ext <;> simp <;> grind,←diffOne h x p q]
  apply cancel q
  rw [times q,show ∀ v w : C R, (v+(U-u)*w)*(real x+U)=v*(real x+U)+(U-u)*(w*(real x+U)) by
      intro v w; apply ext <;> simp <;> grind,times q,times q]
  exact diffOne a x p q

theorem neg (p : 0<mag q) (a : C R) : quot (real 0-a) q=real 0-quot a q := by
  apply cancel p
  rw [times p,show ∀ b : C R, (real 0-b)*q=real 0-b*q by
    intro b; apply ext <;> simp <;> grind,times p]

theorem magNeg (z : C R) : mag (real 0-z)=mag z := by
  apply sq_eq (magNN _) (magNN _)
  rw [magSq,magSq]; simp; grind

theorem magQuot (p : 0<mag q) (a : C R) : mag (quot a q)*mag q=mag a := by
  rw [←magMul,times p]

#print axioms diffTwo
end Pole

end Bridge
