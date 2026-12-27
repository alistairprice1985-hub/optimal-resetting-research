import RippleBands

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open YLow Moments Short.Vol Short.RI
namespace Ripple
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e f g h i' t u v x y z r q s A B C D H J K L M N P S T U V W X Y Z α β γ δ ε ξ η ρ σ : R}
variable {n m k i j l : Nat} {E F G w : R → R} {θ φ : Nat → R}

open Robust Brouwer
variable {Z₀ : Nat → R} {η₀ : Nat → R}
variable {Φ : (Nat → R) → R → R} {μ : (Nat → R) → Nat → R}

structure Surface (Z : Nat → R) (K : R) (k : Nat) (q T : R) (θ : Nat → R) (f : R → R) : Prop where
  diff : ∃ g, Short.D f g
  wall : ∀ r, 0≤r → Robust.Quiet Z K k θ r → T<f r ∧ q*T<f r
  dip : ∀ i, i<k → θ i=1 → ∃ r, Within Z K i r ∧ f r<T

namespace Bands
variable (p : Bands Z₀ K k)
include p
theorem pick (hc : CompleteUnit R)
    (a : ∀ θ, Brouwer.Box k θ → Surface Z₀ K k q T θ (Φ θ)) :
    ∃ μ : (Nat → R) → Nat → R,
      ∀ θ, Brouwer.Box k θ → ∀ i, i<k → Lowest Z₀ K i (Φ θ) (μ θ i) := by
  have F (θ : Nat → R) (i : Nat) : ∃ x, Brouwer.Box k θ → i<k → Lowest Z₀ K i (Φ θ) x := by
    by_cases j : Brouwer.Box k θ
    · obtain ⟨G,d⟩ := (a θ j).diff
      obtain ⟨r,u,v,s⟩ := d.minimum hc (le_of_lt (level_pos p.kp (p.pos _))) (p.levelDown i)
      exact ⟨Φ θ r,fun _ _ => ⟨r,u,v,rfl,s⟩⟩
    exact ⟨0,fun e => False.elim (j e)⟩
  exact ⟨fun θ i => Classical.choose (F θ i),
    fun θ j i l => Classical.choose_spec (F θ i) j l⟩

theorem minChange (l : i<k) (u : Lowest Z₀ K i F x) (v : Lowest Z₀ K i G y)
    (a : ∀ r, 0≤r → r≤1 → F r-G r≤ε) : x-y≤ε := by
  obtain ⟨_,_,_,_,h⟩ := u
  obtain ⟨r,d,e,t,_⟩ := v
  have := h r d e
  have := a r (le_trans (le_of_lt (level_pos p.kp (p.pos _))) d) (le_trans e (p.under l))
  grind

theorem tune (hc : CompleteUnit R)
    (a : ∀ θ, Brouwer.Box k θ → Surface Z₀ K k q T θ (Φ θ)) (v : Moving k Φ)
     :
    ∃ θ, Brouwer.Box k θ ∧ ∀ i, i<k → Lowest Z₀ K i (Φ θ) T := by
  obtain ⟨μ,u⟩ := p.pick hc a
  have c₀ : ContinuousOn k (Brouwer.Box k) (fun θ i => T-μ θ i) := by
    intro θ j ε e
    obtain ⟨δ,l,b₀⟩ := v ε e
    refine ⟨δ,l,?_⟩
    intro η z y i h
    have := p.minChange h (u θ j i h) (u η z i h) (b₀ θ η j z y)
    have := p.minChange h (u η z i h) (u θ j i h) (b₀ η θ z j y.symm)
    grind
  have l₀ (θ: Nat → R) (j : Brouwer.Box k θ) (i : Nat) (l : i<k) (z : θ i=0) : T-μ θ i≤0 := by
    obtain ⟨r,d,e,t,_⟩ := u θ j i l
    have := (a θ j).wall r (le_trans (le_of_lt (level_pos p.kp (p.pos _))) d) (p.face z d e)
    grind
  have h₀ (θ: Nat → R) (j : Brouwer.Box k θ) (i : Nat) (l : i<k) (z : θ i=1) : 0≤T-μ θ i := by
    obtain ⟨r,⟨d,e⟩,t⟩ := (a θ j).dip i l z
    obtain ⟨_,_,_,_,j₀⟩ := u θ j i l
    have := j₀ _ (le_of_lt d) (le_of_lt e)
    grind
  obtain ⟨θ,i,v₀⟩ := miranda hc c₀ l₀ h₀
  refine ⟨θ,i,?_⟩
  intro j l
  have z := v₀ j l
  rw [show T=μ θ j by grind];exact u θ i j l
theorem ridge (d : Surface Z₀ K k q T θ F) 
    (lowest : ∀ i, i<k → Lowest Z₀ K i F T) : Ridge k q F := by
  have high := d.wall
  have edgeHigh (i : Nat) := high _ (le_of_lt (level_pos p.kp (p.pos i))) (p.edge θ i)
  have global (r : R) (h : 0≤r) : T≤F r := by
    by_cases z : ∃ i, i<k ∧ Within Z₀ K i r
    · obtain ⟨i,w,⟨x,a⟩⟩ := z
      obtain ⟨_,_,_,_,m⟩ := lowest i w
      exact m r (le_of_lt x) (le_of_lt a)
    exact le_of_lt (high r h (fun i w m => False.elim (z ⟨i,w,m⟩))).1
  have choose (i : Nat) : ∃ x, i<k → Within Z₀ K i x ∧ F x=T := by
    by_cases l : i<k
    · obtain ⟨r,u,v,t,_⟩ := lowest i l
      have := edgeHigh i
      have := edgeHigh (i+1)
      exact ⟨r,fun _ => ⟨by unfold Within;grind,t⟩⟩
    exact ⟨0,fun w => False.elim (l w)⟩
  let τ := fun i => Classical.choose (choose i)
  have pr (i : Nat) (h : i<k) : Within Z₀ K i (τ i) ∧ F (τ i)=T :=
    Classical.choose_spec (choose i) h
  refine ⟨τ,?_,?_⟩
  · intro i l
    obtain ⟨z,e⟩ := pr i l
    rw [e]
    exact ⟨lt_trans (level_pos p.kp (p.pos i)) z.1,global⟩
  intro i j u v
  obtain ⟨z,e⟩ := pr i (by omega)
  have a := lt_of_le_of_lt (p.ordered (show i+1≤j by omega)) (pr j v).1.1
  exact ⟨lt_trans z.2 a,_,z.2,a,by rw [e];exact (edgeHigh (i+1)).2⟩


end Bands
end Ripple

