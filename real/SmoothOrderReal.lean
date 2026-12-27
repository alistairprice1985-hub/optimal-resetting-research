import SmoothOrder
import RealPolynomial
import SharpOrder

namespace RealRestart
open Prism.JunctionLink Arbor Optical.Taper

def PolynomialAttain (K L₁ L₂ u A : ℝ) :=
  ∃ p q : Polynomial ℝ, ∃ g : Medium flat (fun x => p.eval x) (fun x => q.eval x)
      (u/2) (1-u/2) L₁ L₂ K,
    ∃ qs : List ℝ,qs.Nodup ∧ (∀ r∈qs,Global (physicalMean g complete) r) ∧
      1≤qs.length ∧ A≤10^161*(qs.length:ℝ)^4

def PolynomialExact (b c K L₁ L₂ B : ℝ) (qs : List ℝ) :=
  ∃ p q : Polynomial ℝ, ∃ g : Medium flat (fun x => p.eval x) (fun x => q.eval x) b c L₁ L₂ K,
    (∀ x, Global (physicalMean g complete) x ↔ x∈qs) ∧
    ∀ r,0≤r → B≤b*physicalMean g complete r ∧ (B=b*physicalMean g complete r ↔ r∈qs)

/-- The growth order is attained with polynomial speeds
on each reflecting segment and unit speed on the entire path. -/
theorem polynomialOrder {K L₁ L₂ : ℝ} (kp : 1≤K) (l : 0<L₁) (r : 0<L₂) :
    ∃ u k, Index K L₁ L₂ u k ∧
      Ceil complete K L₁ L₂ (score K u k) ∧ PolynomialAttain K L₁ L₂ u (score K u k) := by
  obtain ⟨u,k,h,v,w,z,a,b,g,t⟩:=PolynomialArms.order complete kp l r
  obtain ⟨P,rfl⟩:=asPolynomial a
  obtain ⟨Q,rfl⟩:=asPolynomial b
  exact ⟨u,k,h,v,P,Q,g,t⟩

theorem polynomialAt {K L₁ L₂ u : ℝ} {k : ℕ} (kp : 1≤K) (i : Index K L₁ L₂ u k) :
    Ceil complete K L₁ L₂ (score K u k) ∧ PolynomialAttain K L₁ L₂ u (score K u k) := by
  obtain ⟨v,w,z,a,b,g,t⟩:=PolynomialArms.perIndex complete kp i
  obtain ⟨P,rfl⟩:=asPolynomial a
  obtain ⟨Q,rfl⟩:=asPolynomial b
  exact ⟨v,P,Q,g,t⟩

/-- Before the list is chosen, one interval and one optimal value B/b
work for every prescription of m interior rates. -/
theorem prescribePolynomials {b c K L₁ L₂ H : ℝ} {m n : ℕ}
    (kp : 1≤K) (bp : 0<b) (cp : 0<c) (unit : b+c=1) (small : 2*b≤1)
    (dim : n=2*m) (pos : 1≤m)
    (low : 1≤H) (hi : H^3≤(n:ℝ)) (span : Switches.Brownian.exp (H/4)≤(n:ℝ))
    (l₁ : Switches.Brownian.exp (H/4)≤b⁻¹*L₁) (l₂ : Switches.Brownian.exp (H/4)≤b⁻¹*L₂)
    (capacity : 10^76*(n:ℝ)^4≤K*b^2*H^2) :
    ∃ x y B,0<x ∧ x<y ∧ 2≤10^44*(n:ℝ)^3*(y-x) ∧
      B*H^2=64*10^68*(n:ℝ)^4 ∧
      ∀ qs : List ℝ,qs.length=m → (∀ r∈qs,x<r ∧ r<y) → PolynomialExact b c K L₁ L₂ B qs := by
  letI : Bridge.Euclidean ℝ := Classical.choice (Bridge.metric complete)
  obtain ⟨x,y,B,l,u,h,v,s⟩:=PolynomialArms.select complete Switches.Brownian.exponential kp bp cp unit small
    dim pos low hi span l₁ l₂ capacity
  refine ⟨x,y,B,l,u,h,v,?_⟩
  intro qs d j
  obtain ⟨w,z,a,b,g,t⟩:=s qs d j
  obtain ⟨P,rfl⟩:=asPolynomial a
  obtain ⟨Q,rfl⟩:=asPolynomial b
  exact ⟨P,Q,g,t⟩

#print axioms polynomialOrder
#print axioms polynomialAt
#print axioms prescribePolynomials
end RealRestart


