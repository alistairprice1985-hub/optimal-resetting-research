import FixedRates
import FixedPaid
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper Mixture Critical
namespace Fixed
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {d m n : Nat} {B C D a x y : R} {p q f g : R → R}
open FirstStep Transient Degree
variable {δ A r t : R}
variable {xs : List R} {e : R} {u : Nat → R}

theorem qsd (d : Nat) (δ : R) :
    normalized (fun _ _ => center R d) (states d) ∧
    (∀ j ∈ states d, total (states d) (fun i => center R d*H d δ i j 0)=center R d) := by
  have c := (cen (R:=R) d).2.2
  constructor
  · intro t; rw [blendTotal,constTotal,size,Semiring.natCast_succ]; grind
  intro j hj
  have a : total (states d) (fun i => J R d i j)=0 := by
    rw [split,total]
    have k : total (tail d) (fun i => J R d i j) =
        total (tail d) (fun i => row R d i j) := by
      apply congrTotal; intro i hi; rw [J,if_neg (by have := other.mp hi; omega)]
    rw [k,J,if_pos rfl]; grind
  have b : total (states d) (fun i => pick R i j)=1 := by
    rw [single _ (nd d) j hj _ (by intros; unfold pick; grind),pick,if_pos rfl]
  rw [scale]
  simp only [H,minus,scale,b,a,constTotal,size,Semiring.natCast_succ]
  grind

def Stationary (n : Nat) (δ A e : R) (xs : List R) :=
  ∃ u f q, Near (n+1) u A ∧
    FiniteChain.Physical (H (n+1) δ) (states (n+1)) (fun i _ => u i) 0 ∧
    Response (n+1) δ u f ∧ f 0=e ∧ Expr f ∧ Expr q ∧
    (∀ r, 0 ≤ r → mean (n+1) δ u r=compact f (chart r)) ∧
    (∀ r, 0 ≤ r → 0 < bot f (chart r) ∧ 0 < positiveFactor f q (chart r) ∧
      ∃ D, RateSlope (mean (n+1) δ u) r D ∧
       (0 < r → HasDerivative (mean (n+1) δ u) r D) ∧
       (D=0 ↔ r ∈ xs) ∧
       D*(2+r)^(n+2)*rateProd xs (-1)=e*(1+e)*rateProd xs r*positiveFactor f q (chart r))

theorem derivativeFactor (hr : 0 ≤ r) (x : R) (u : ∀ i ∈ xs, 0 ≤ i) (k : xs.length ≤ n) :
    let a := e*(1+e)*roots (paddedList n xs) (chart r)*x
    let D := a/((2+r)*(2+r))
    D*(2+r)^(n+2)*rateProd xs (-1)=e*(1+e)*rateProd xs r*x := by
  intro a D
  have j : D*((2+r)*(2+r))=a := denom (mul_pos (by grind) (by grind))
  have g := congrArg (·*((2+r)^n*rateProd xs (-1))) j
  have := congrArg (·*(e*(1+e)*x)) (rateEq u k hr)
  rw [Semiring.pow_succ,Semiring.pow_succ]
  unfold a at *
  grind

theorem all (hc : CompleteUnit R) (n : Nat) :
    ∃ δ : R, Safe (n+1) δ ∧ (states (n+1)).length=n+2 ∧
      (∀ i j, i ≠ j → H (n+1) δ i j 0 < 0) ∧
      (∀ j ∈ states (n+1), total (states (n+1)) (fun i =>
        center R (n+1)*H (n+1) δ i j 0)=center R (n+1)) ∧
      ∀ A : R, 0 < A →
      (∃ ρ : R, 0 < ρ ∧ ∀ xs : List R, xs.length ≤ n → (∀ i ∈ xs, 0 ≤ i) →
       ∀ e : R, -ρ ≤ e → e ≤ ρ → e ≠ 0 → Stationary n δ A e xs) ∧
      (∃ m : R, 0 < m ∧ ∀ xs : List R, (∀ x ∈ xs, 0 ≤ x) → ∀ z : Bool,
        2*xs.length+z.toNat ≤ n+1 → Reach (n+1) δ A 0 m xs z) ∧
      (∀ xs : List R, (∀ x ∈ xs, 0 ≤ x) → ∀ z : Bool, 2*xs.length+z.toNat ≤ n+2 →
        ∃ ρ : R, 0 < ρ ∧ ∀ h, 0 < h → h < ρ → ∃ m, 0 < m ∧ Reach (n+1) δ A h m xs z) := by
  obtain ⟨δ,h,len,neg,p⟩ := prescription hc n
  refine ⟨δ,h,len,neg,(qsd _ δ).2,?_⟩
  intro A ap
  obtain ⟨ρ,rp,j⟩ := p A ap
  refine ⟨⟨ρ,rp,?_⟩,fixed h ap,fun _ t _ k => paid hc h ap t k⟩
  intro xs k t e l v w
  obtain ⟨a,b⟩ := paddedNodes t k
  obtain ⟨u,f,q,near,phys,resp,id,ef,eq,g,c⟩ := j _ a b e l v w
  refine ⟨u,f,q,near,phys,resp,id,ef,eq,g,?_⟩
  intro r hr
  have j1 := chartInfo hr
  obtain ⟨bp,fp,d,y⟩ := c (chart r) (by grind) (by grind)
  have m := liftChart hr g d
  refine ⟨bp,fp,_,m,fun z => interior z m,?_,derivativeFactor hr _ t k⟩
  rw [←paddedEq t k hr,←y]
  have q1 : 0 < (2+r)*(2+r) := mul_pos (by grind) (by grind)
  constructor
  · intro t
    have g1 := denom (x:=e*(1+e)*roots (paddedList n xs) (chart r)*positiveFactor f q (chart r)) q1
    rw [t] at g1
    grind
  · intro t; rw [t,Field.div_eq_mul_inv]; grind

#print axioms qsd
#print axioms all
end Fixed
