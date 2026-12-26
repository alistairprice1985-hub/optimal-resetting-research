import Serial
import Affine
open Std Lean.Grind Lean.Grind.OrderedRing Upper Mixture
namespace Serial
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- A single pair of endpoint lists generates the entire control family
    by affine interpolation, with a common polynomial family for A. -/
theorem affineFamily (m : Nat) :
    let e : R := ((16:R)^(m+2))⁻¹
    let a : R := 1+(-1:R)^(m+1)*e
    ∃ (q dq : Fn R) (xs ys : List R), Poly (m+4) q dq ∧ 0 < q 0 0 ∧
      xs.length=m+3 ∧ ys.length=m+3 ∧
      ∀ t : R, -1 ≤ t → t ≤ 1 →
        let ws := affine t xs ys
        ∃ M : R → R, Sharp.Model M (q t) e t (m+1) ∧ M 0 = 1 ∧
         ws.length = m+3 ∧ (∀ w ∈ ws, 0 < w) ∧ ws.sum=1 ∧
         (∀ r : R, 0 < r → M r = restartMean r (laplace a r (2*(2+r)⁻¹) ws)) ∧
         ∀ z : R, (2-z)*series a z ws = 2-(2-a)*z +
           e*(-2*(1-z)^(m+3)+(2-z)*z^m*((t*((2:R)^m)⁻¹)*(1-z)^2)) := by
  obtain ⟨ep,ap,q,dq,hq,q0,eq⟩ := prepare (R:=R) m
  obtain ⟨_,xs,ys,lx,ly,atControl⟩ := affineObjective (R:=R) m
  refine ⟨q,dq,xs,ys,hq,q0,lx,ly,?_⟩
  intro t lo hi
  obtain ⟨len,pos,norm,ev,good⟩ := atControl t lo hi
  let a : R := 1+(-1:R)^(m+1)*((16:R)^(m+2))⁻¹
  obtain ⟨M,model,m0,mp⟩ := serialAt m (t:=t) ap ep eq
    (fun r => laplace a r (2*(2+r)⁻¹) (affine t xs ys))
    (fun r hr => ⟨(good r hr).1,(good r hr).2.2⟩)
  exact ⟨M,model,m0,len,pos,norm,mp,ev⟩

#print axioms affineFamily
end Serial
