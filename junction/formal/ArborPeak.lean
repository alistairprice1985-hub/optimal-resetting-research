import ArborCut
import ArborTransport
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short.Vol Short.RI
namespace Arbor
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}
variable {N i j : Nat} {L M X Y E W α β : R}
variable {F G f g u h ρ : R → R}

variable {U V : Nat → R → R}

structure Limb (L s : R) (ρ : R → R) (U V : Nat → R → R) (N : Nat) : Prop where
  seed : U 0=fun _ => 1
  law : ∀ i, i≤N → Poisson L s ρ (U i) (U (i+1)) (V (i+1))
  start : ∀ i, i≤N → 0≤U (i+1) 0
  endpt : ∀ i, i≤N → V (i+1) L=0

theorem Limb.positive (a : Limb L s ρ U V N) (hc : CompleteUnit R) (hs : 0<s) :
    ∀ i, i≤N+1 → Nonneg L (U i) := by
  intro i
  induction i with
  | zero =>
    intro _
    rw [a.seed]
    exact fun _ _ => zero_le_one
  | succ i ih =>
    intro n
    have k : i≤N := by omega
    exact (((a.law i k).base hs (ih (by omega))).start hc
      (fun _ => by rw [a.endpt _ k]; exact le_refl _)).2 (a.start i k)

/-- A peak on the whole reflecting arm, or on a Dirichlet subinterval. -/
structure Peak (L s : R) (ρ : R → R) (X : R) : Prop where
  inside : 0<X ∧ X≤L
  data : ∃ t h g, X≤t ∧ t≤L ∧ Trial t s ρ h g ∧ h 0=0 ∧ 0<h X ∧
    (∀ x, Inside t x → h x≤h X) ∧ (h t=0 ∨ (t=L ∧ g t=0))

theorem Limb.lower (a : Limb L s ρ U V N) (hc : CompleteUnit R) (hs : 0<s)
    (peak : Peak L s ρ X) :
    ∀ i, i≤N → 1≤(2*s)^(i+1)*U (i+1) X := by
  obtain ⟨t,h,g,k,r,v,m,p,z,l⟩ := peak.data
  have t0 := le_trans (le_of_lt peak.inside.1) k
  have nn := a.positive hc hs
  have all : ∀ j, j≤N+1 → Nonneg t (minus (pw (h X) s j) (U j) h) := by
    intro j
    induction j with
    | zero =>
      intro _ y iy
      rw [a.seed]
      dsimp only [minus,pw]
      rw [Semiring.pow_zero]
      have := z _ iy
      grind
    | succ i ih =>
      intro ni
      have j : i≤N := by omega
      have b := ((a.law i j).cut t0 r).edge hc hs v (ih (by omega))
      rw [←step] at b
      have w : 0≤pw (h X) s (i+1) := mul_nonneg (le_of_lt p)
        (le_of_lt (Moments.power_pos (show 0<2*s by grind) _))
      refine (b.start hc ?endpt).2 ?target
      case target =>
        have := mul_nonneg w (a.start _ j)
        dsimp only [minus]
        grind
      intro e
      dsimp only [minus] at *
      rcases l with q|⟨rfl,q⟩
      · have := mul_nonneg w (nn (i+1) (by omega) t ⟨t0,r⟩)
        grind
      rw [a.endpt _ j,q]
      grind
  intro i ni
  have x := all (i+1) (by omega) X ⟨le_of_lt peak.inside.1,k⟩
  dsimp only [minus,pw] at x
  apply (mul_le_mul_iff_of_pos_left p).mp
  grind

#print axioms Limb.lower

end Arbor
