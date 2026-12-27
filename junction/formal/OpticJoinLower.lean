import OpticJoin
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Bridge Moments
namespace Optical.Join
open Optical.Taper Optical.Lattice
open Short.RI Short.Vol
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y z w r h l L B X K D ε γ : R}
variable {n k j i m N : Nat} {p q : Nat → R} {E : R → R} {u v U V : C R}
theorem anchor (i : 0<d) (s : stop m p) :
    ∃ v : C R, v*(real 1+real d)=real d-real 1 ∧ valP (mask d p) (m+1) v=real 0 := by
  let t := (d-1)*(1+d)⁻¹
  have q : t*(1+d)=d-1 := by
    unfold t
    rw [Semiring.mul_assoc,Field.inv_mul_cancel (show 1+d≠0 by grind),Semiring.mul_one]
  refine ⟨real t,?_,?_⟩
  · apply Bridge.ext <;> simp <;> grind
  rw [maskAt s,show real (1-d)+real (1+d)*real t=real 0 by apply Bridge.ext <;> simp <;> grind]
  apply Bridge.ext <;> simp <;> grind

theorem transfer (f : x*d*(1-y)=1+y) (D : R) (v : C R) :
    (real D*(real x*(real 1+(real (1-d)+real (1+d)*real y)*v)-real 1)).re=
      D*(x-1)*(1+(1+y)*v.re) := by
  have e : x*(1-d+(1+d)*y)=(x-1)*(1+y) := by grind
  have q := congrArg (fun a=>D*(a*v.re)) e
  simp
  grind
variable {G : Grid E n z d s L ε}
theorem Family.lower (F : Family G D X B K) (hp : Deck (2*n) (64*z) p)
    (hr : 0≤r) (l : 1≤x) (j : x≤L) (eq : r*B=x^2-1) (f : x*d*(1-y)=1+y) :
    D*(x-1)*(1+(1+y)*Taper.read p (2*n) y)-D*ε*(x-1)≤F.Y p r := by
  obtain ⟨v,gv,ev⟩ := anchor G.setup.dp hp.1
  have g := covered hp (le_of_lt G.setup.dp) G.d1 G.hn G.zp
  have u : real y*(real 1+real d*real x)=real d*real x-real 1 := by
    apply Bridge.ext <;> simp <;> grind
  have m := (F.installed p hp).realBound G.setup g l j u gv ev (F.solver p hp) hr eq
  rw [maskAt hp.1,transfer f] at m
  rw [F.Yeq hp]
  exact m
#print axioms Family.lower
end Optical.Join
