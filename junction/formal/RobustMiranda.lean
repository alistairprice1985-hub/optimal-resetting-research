import RobustRates
import ShortCalculus
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open YLow Moments Short.Vol Short.RI
namespace Robust
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v A B C D H K L M N P Q S T V W X Y Z δ α β γ ε ρ σ q : R}
variable {j i n m k : Nat} {f g w F G U J : R → R}
variable {Z : Nat → R} {θ η : Nat → R}
variable {Φ : (Nat → R) → R → R} {μ : (Nat → R) → Nat → R}
open Brouwer


def Lowest (Z : Nat → R) (K : R) (i : Nat) (f : R → R) (m : R) : Prop :=
  ∃ r:R, level K (Z i)≤r ∧ r≤level K (Z (i+1)) ∧ f r=m ∧
    ∀ t, level K (Z i)≤t → t≤level K (Z (i+1)) → m≤f t

structure Chart (Z : Nat → R) (K : R) (k : Nat) (q A : R) (θ : Nat → R) (f : R → R) : Prop where
  diff : ∃ g, Short.D f g
  wall : ∀ r, 0≤r → Quiet Z K k θ r → A≤9*f r
  dip : ∀ i, i<k → θ i=1 → ∃ r, Within Z K i r ∧ 10*q*f r<A

def Moving (k : Nat) (Φ : (Nat → R) → R → R) :=
  ∀ ε:R, 0<ε → ∃ δ, 0<δ ∧ ∀ θ η, Box k θ → Box k η → Near k δ θ η →
    ∀ r, 0≤r → r≤1 → Φ θ r-Φ η r≤ε

namespace Scales
variable (p : Scales k b K q N Z)
include p

theorem pick (hc : CompleteUnit R)
    (a : ∀ θ, Box k θ → Chart Z K k q A θ (Φ θ)) :
    ∃ μ : (Nat → R) → Nat → R,
      ∀ θ, Box k θ → ∀ i, i<k → Lowest Z K i (Φ θ) (μ θ i) := by
  have f (θ : Nat → R) (i : Nat) : ∃ x, Box k θ → i<k → Lowest Z K i (Φ θ) x := by
    by_cases j : Box k θ
    · obtain ⟨g,d⟩ := (a θ j).diff
      obtain ⟨r,u,v,s⟩ := d.minimum hc (le_of_lt (level_pos p.kp (p.pos _))) (p.levelDown i)
      exact ⟨Φ θ r,fun _ _ => ⟨r,u,v,rfl,s⟩⟩
    exact ⟨0,fun e => False.elim (j e)⟩
  exact ⟨fun θ i => Classical.choose (f θ i),
    fun θ j i l => Classical.choose_spec (f θ i) j l⟩

theorem minChange (l : i<k) (u : Lowest Z K i f x) (v : Lowest Z K i g y)
    (a : ∀ r, 0≤r → r≤1 → f r-g r≤ε) : x-y≤ε := by
  obtain ⟨_,_,_,_,h⟩ := u
  obtain ⟨r,d,e,t,_⟩ := v
  have := h r d e
  have := a r (le_trans (le_of_lt (level_pos p.kp (p.pos _))) d) (le_trans e (p.under l))
  grind

theorem tune (hc : CompleteUnit R)
    (a : ∀ θ, Box k θ → Chart Z K k q A θ (Φ θ)) (v : Moving k Φ)
    (tp : 0<T) (eq : 10*q*T=A) :
    ∃ θ, Box k θ ∧ ∀ i, i<k → Lowest Z K i (Φ θ) T := by
  obtain ⟨μ,u⟩ := p.pick hc a
  have m := p.barrier
  have g : 9*T<A := by have := mul_le_mul_of_nonneg_right m (le_of_lt tp); grind
  have c₀ : ContinuousOn k (Box k) (fun θ i => T-μ θ i) := by
    intro θ j ε e
    obtain ⟨δ,l,b₀⟩ := v ε e
    refine ⟨δ,l,?_⟩
    intro η z y i h
    have := p.minChange h (u θ j i h) (u η z i h) (b₀ θ η j z y)
    have := p.minChange h (u η z i h) (u θ j i h) (b₀ η θ z j y.symm)
    grind
  have l₀ (θ: Nat → R) (j : Box k θ) (i : Nat) (l : i<k) (z : θ i=0) : T-μ θ i≤0 := by
    obtain ⟨r,d,e,t,_⟩ := u θ j i l
    have := (a θ j).wall r (le_trans (le_of_lt (level_pos p.kp (p.pos _))) d) (p.face z d e)
    grind
  have h₀ (θ: Nat → R) (j : Box k θ) (i : Nat) (l : i<k) (z : θ i=1) : 0≤T-μ θ i := by
    obtain ⟨r,⟨d,e⟩,t⟩ := (a θ j).dip i l z
    obtain ⟨_,_,_,_,j₀⟩ := u θ j i l
    have := j₀ _ (le_of_lt d) (le_of_lt e)
    have h : Φ θ r<T := (mul_lt_mul_iff_of_pos_left (show 0<10*q by grind)).mp (by rw [eq];exact t)
    grind
  obtain ⟨θ,i,v₀⟩ := miranda hc c₀ l₀ h₀
  refine ⟨θ,i,?_⟩
  intro j l
  have z := v₀ j l
  rw [show T=μ θ j by grind];exact u θ i j l
end Scales
#print axioms Scales.tune
end Robust
