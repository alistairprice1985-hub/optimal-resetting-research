import Certified
import SwitchReal
import TaperOrder

namespace RealRestart
open Prism.JunctionLink Arbor Optical.Taper

/-- For positive prescribed lengths, universal upper bounds on local minima
and stationary multiplicity, and a matching construction of global minima. -/
theorem sharpOrder {K L₁ L₂ : ℝ} (kp : 1≤K) (l : 0<L₁) (r : 0<L₂) :
    ∃ u k, Index K L₁ L₂ u k ∧
      Ceil complete K L₁ L₂ (score K u k) ∧ Attain complete K L₁ L₂ u (score K u k) :=
  Optical.Taper.order complete kp l r

theorem sharpAt {K L₁ L₂ u : ℝ} {k : ℕ} (kp : 1≤K) (i : Index K L₁ L₂ u k) :
    Ceil complete K L₁ L₂ (score K u k) ∧ Attain complete K L₁ L₂ u (score K u k) :=
  Optical.Taper.perIndex complete kp i

/-- Before the list is chosen, one interval and one optimal value B/b
work for every prescription of m interior rates. -/
theorem prescribe {b c K L₁ L₂ H : ℝ} {m n : ℕ}
    (kp : 1≤K) (bp : 0<b) (cp : 0<c) (unit : b+c=1) (small : 2*b≤1)
    (dim : n=2*m) (pos : 1≤m)
    (low : 1≤H) (hi : H^3≤(n:ℝ)) (span : Switches.Brownian.exp (H/4)≤(n:ℝ))
    (l₁ : Switches.Brownian.exp (H/4)≤b⁻¹*L₁) (l₂ : Switches.Brownian.exp (H/4)≤b⁻¹*L₂)
    (capacity : 10^76*(n:ℝ)^4≤K*b^2*H^2) :
    ∃ x y B,0<x ∧ x<y ∧ 2≤10^44*(n:ℝ)^3*(y-x) ∧
      B*H^2=64*10^68*(n:ℝ)^4 ∧
      ∀ qs : List ℝ,qs.length=m → (∀ r∈qs,x<r ∧ r<y) → Exact complete b c L₁ L₂ K B qs := by
  letI : Bridge.Euclidean ℝ := Classical.choice (Bridge.metric complete)
  exact Optical.Taper.select complete Switches.Brownian.exponential kp bp cp unit small
    dim pos low hi span l₁ l₂ capacity

#print axioms sharpOrder
#print axioms sharpAt
#print axioms prescribe
end RealRestart

