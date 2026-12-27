import RippleLoad

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open YLow Moments Short.Vol Short.RI Switch.BM
namespace Ripple
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e f g h i' t u v x y z r q s A B C D H J K L M N P S T U V W X Y Z α β γ δ ε ξ η ρ σ : R}
variable {n m k i j l : Nat} {E F G w : R → R} {θ φ : Nat → R}

variable {D₀ : Nat → R} {v₀ : Nat → R → R} {hc : CompleteUnit R}
open Brouwer

theorem decay (e₀ : Exponential E) (x : R) :
    (1+2*x)*E (-(2*x))≤1 ∧ 4*x*E (-(2*x))≤1 := by
  have p := e₀.pos (-(2*x))
  have a := mul_le_mul_of_nonneg_right (e₀.lower (2*x)) (le_of_lt p)
  rw [e₀.inverse] at a
  have b : 4*x≤E (2*x) := by
    by_cases h : 0≤x
    · have j := e₀.lower x
      have := product (show 0≤1+x by grind) (show 0≤1+x by grind) j j
      have := sq_nonneg (a:=1-x)
      rw [show 2*x=x+x by grind,e₀.add]
      grind
    have := e₀.pos (2*x);grind
  have k := mul_le_mul_of_nonneg_right b (le_of_lt p)
  rw [e₀.inverse] at k
  exact ⟨a,k⟩

theorem reserve (l : 0<x) (p : 0<t) (u : (1+2*x)*t≤1) (d : 16*δ≤1)
    (j : (1-δ)*(1-t)≤H) :
    (x≤1 → 5*x≤8*H) ∧ (1≤x → 5≤8*H) := by
  have := mul_pos l p
  have := mul_nonneg (show 0≤1-16*δ by grind) (show 0≤1-t by grind)
  constructor
  · intro h
    have := mul_nonneg (show 0≤1-x by grind) (show 0≤1-t by grind)
    grind
  intro h
  have := mul_le_mul_of_nonneg_right h (le_of_lt p)
  grind

def Safe (η α t H : R) := 0<H ∧ (η≤1 → 5*η≤8*H) ∧ (1≤η → 5≤8*H) ∧ 1-α-2*t≤H

theorem protect (l : 0<η) (a : 0<α) (u : 4*η*t≤1)
    (p : Safe η α t H) (q : Safe η α t J) :
    η*(1-2*α)≤H+J+η*(H*J) := by
  obtain ⟨h,i,j,k⟩ := p
  obtain ⟨v,r,s,w⟩ := q
  have := mul_pos l a
  by_cases small : η≤1
  · have := i small;have := r small; have := mul_pos l (mul_pos h v);grind
  have := j (by grind)
  have := s (by grind)
  have z : 1-2*α-4*t≤H*J := by
    by_cases y : 0≤1-α-2*t
    · have := product y y k w
      have := sq_nonneg (a:=α+2*t)
      grind
    have := mul_pos h v;grind
  have := mul_le_mul_of_nonneg_left z (le_of_lt l)
  grind

variable {f₀ g₀ : R → R}

namespace Plan
variable (p : Plan M u B b α D₀ n k)
include p

variable (e₀ : Exponential E) (j₀ : Installed E D₀ n v₀)
include e₀ j₀

theorem safe (l : 2*b≤L) (h : 0<ξ) (eq : ξ^2=B*r) (y : Brouwer.Box k θ)
    (v : Robust.Trace (profile B α v₀ θ k) L (2*B) r ρ f₀ g₀)
    (u₀ : Quiet u D₀ θ k (2*ξ)) :
    ∃ H, ξ*ρ=B*H ∧ r*ρ=ξ*H ∧ Safe (b*ξ) α (E (-(2*(b*ξ)))) H := by
  obtain ⟨H,h₀,i,j,c,s,_⟩ := p.read e₀ j₀ l h eq y v
  have z := mul_le_mul_of_nonneg_left l (le_of_lt h)
  have o := e₀.mono (show -(ξ*L)≤ -(2*(b*ξ)) by grind)
  have := mul_le_mul_of_nonneg_left o (show 0≤1-noise M α n by have := p.errcap;grind)
  have a := reserve (mul_pos p.depth h) (e₀.pos (-(2*(b*ξ)))) (decay e₀ _).1
    p.errcap (H:=H) (by grind)
  have := mul_le_mul_of_nonneg_left (p.outside e₀ (show 0<2*ξ by grind) y u₀) (le_of_lt p.ap)
  have := p.error
  have := p.ap
  exact ⟨H,i,j,h₀,a.1,a.2,by grind⟩

theorem discount (l : 2*b≤L) (h : 0<ξ) (eq : ξ^2=B*r) (y : Brouwer.Box k θ)
    (v : Robust.Trace (profile B α v₀ θ k) L (2*B) r ρ f₀ g₀)
    (i₀ : i<k) (w : θ i=1) (a : 2*ξ*D₀ i=1) (z : 1≤α*(b*ξ)) :
    ∃ H, ξ*ρ=B*H ∧ r*ρ=ξ*H ∧ 0<H ∧ H≤1-120*α := by
  obtain ⟨H,h₀,p₁,p₂,_,_,d⟩ := p.read e₀ j₀ l h eq y v
  have q := mul_le_mul_of_nonneg_left l (le_of_lt h)
  have o := e₀.mono (show -(ξ*L)≤ -(2*(b*ξ)) by grind)
  have := mul_le_mul_of_nonneg_right z (le_of_lt (e₀.pos (-(2*(b*ξ)))))
  have := mul_le_mul_of_nonneg_left (decay e₀ (b*ξ)).2 (le_of_lt p.ap)
  have := mul_le_mul_of_nonneg_left (p.center e₀ (show 0<2*ξ by grind) y i₀ w a) (le_of_lt p.ap)
  have := p.error
  have := p.ap
  exact ⟨H,p₁,p₂,h₀,by grind⟩

end Plan
end Ripple

