import PositionFineInterval

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge Moments
namespace Optical.Taper.Fixed
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {r s t x y z a b c d e h u v w A B D E H K L M X Y Z δ α β γ ε : R}
variable {d₀ s₀ B₀ e₀ κ₁ κ₂ q g : R}
variable {j i n m k N : Nat} {f F V A₀ P S₁ S₂ E₀ : R → R} {S : R → Prop}
variable {p l τ : Nat → R} {rev : Bool}
open Short.Vol Short.RI Short.Taylor YLow
variable {C₀ S₀ X₀ Y₀ : R → R → R}
variable {M₀ A₂ : R → R} {A₁ : (Nat → R) → R → R}
variable {J₀ : Kernel (1:R)} {Jc : Kernel c}
variable {mode : Boundary.Design R}
variable {P₀ T₀ V₀ W₀ : R → Jet R}

open Brouwer (Scalar Box)
variable {θ : Nat → R} {F₀ : Nat → Nat → R}
variable {σ L₁ L₂ ε₀ : R}

namespace Precise
variable {κ ℓ T Δ : R} {G₀ : Join.Grid E₀ n z d s L ε}

open Fine Prism.JunctionLink

theorem insideHit (u : Budget n k σ) (a : Centres n k σ τ)
    (g : Scale n d₀ d t B)
    (h₀ : Signs τ θ n k d₀ d t b B σ M₀)
    (tuned : Intervals τ k d t b B σ M₀) (i) (v : i<k) :
    ∃ r,0<r ∧ rate t d (τ i-σ)≤r ∧ r<rate t d (τ i+σ) ∧ b*M₀ r=B := by
  obtain ⟨x,l,r,z,_⟩:=tuned i v
  have o:=a.arc i v
  have p:=lt_of_lt_of_le (edges u o g.tiny (le_of_lt g.dp) g.tp).1 l
  have :=u.pos
  have j:= (h₀.high (τ i+σ) (o.window u g.inner (by grind) (le_refl _))
    (a.edge u v _)).1
  have m : b*M₀ x=B := by
    unfold costDifference at z
    apply le_antisymm
    · apply (mul_le_mul_iff_of_pos_left p).mp;grind
    apply (mul_le_mul_iff_of_pos_left p).mp;grind
  exact ⟨x,p,l,by grind,m⟩

theorem select (u : Budget n k σ) (a : Centres n k σ τ)
    (g : Scale n d₀ d t B) (bp : 0<b)
    (h₀ : Signs τ θ n k d₀ d t b B σ M₀)
    (tuned : Intervals τ k d t b B σ M₀)
    (low : ∀ r,0≤r → B≤b*M₀ r) :
    Robust.Selected k (1+σ^13) M₀ := by
  have ex (i:Nat) : ∃ r,i<k → 0<r ∧ rate t d (τ i-σ)≤r ∧
      r<rate t d (τ i+σ) ∧ b*M₀ r=B := by
    by_cases v : i<k
    · obtain ⟨r,h⟩:=insideHit u a g h₀ tuned i v
      exact ⟨r,fun _=>h⟩
    exact ⟨0,fun t =>False.elim (v t)⟩
  let w:=fun i => Classical.choose (ex i)
  have wi (i) (v:i<k) : 0<w i ∧ rate t d (τ i-σ)≤w i ∧
      w i<rate t d (τ i+σ) ∧ b*M₀ (w i)=B := Classical.choose_spec (ex i) v
  refine ⟨w,?_,?_⟩
  · intro i v
    refine ⟨le_of_lt (wi i v).1,?_⟩
    intro x l
    exact (mul_le_mul_iff_of_pos_left bp).mp (by rw [(wi i v).2.2.2];exact low x l)
  intro i j l m
  have r:=wi i (by omega)
  have t₀:=lt_of_lt_of_le (separate u a g.tiny g.tp l m) (wi j m).2.1
  refine ⟨lt_trans r.2.2.1 t₀,_,r.2.2.1,t₀,?_⟩
  have op:=u.pos
  have y:=a.arc i (by omega)
  have s₁:=(h₀.high (τ i+σ) (y.window u g.inner (by grind) (le_refl _))
    (a.edge u (by omega) _)).2 (by have :=y.lo;grind)
  have lt : σ^13<σ^12 := by
    have :=mul_lt_mul_of_pos_left (show σ<1 by have :=u.tiny;grind) (power_pos u.pos 12)
    rw [Semiring.pow_succ];grind
  have g₁:=mul_lt_mul_of_pos_right lt g.bp
  apply (mul_lt_mul_iff_of_pos_left bp).mp
  have :=congrArg (fun x => (1+σ^13)*x) r.2.2.2
  grind (ematch := 0)

#print axioms select

end Precise
end Optical.Taper.Fixed

