import ArborPeak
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

theorem rightDerivative (hc : CompleteUnit R) (hl : 0<L)
    (p : Pr L F f) (q : Pr L f g) (h : Nonneg L F) (z : F 0=0) :
    0≤f 0 := by
  by_cases e : f 0<0
  · obtain ⟨a,k,d,_⟩ := smaller (show 0< -f 0 by grind) hl
    obtain ⟨b,t,w⟩ := localHigh q hc ⟨le_refl _,le_of_lt hl⟩ (show f 0< -a by grind)
    obtain ⟨x,l,v,y⟩ := smaller t hl
    have := up p hc (le_refl _) (le_of_lt l) (le_of_lt y) (a:=-a)
      (fun i i1 i2 => le_of_lt (w i ⟨i1,le_trans i2 (le_of_lt y)⟩ (by grind) (by grind)))
    have := h x ⟨le_of_lt l,le_of_lt y⟩
    have := mul_pos l k
    grind
  grind

theorem Limb.admittance (a : Limb L s ρ U V N) (hc : CompleteUnit R) (hs : 0<s)
    (z : ∀ i, i≤N → U (i+1) 0=0) (peak : Peak L s ρ X) :
    ∀ i, i≤N → 1≤pw X s (i+1)*V (i+1) 0 := by
  obtain ⟨p,q⟩ := peak.inside
  have u := a.lower hc hs peak
  have y := root hc hs ((a.law _ (Nat.zero_le _)).cut (le_of_lt p) q).floor
  have all : ∀ j, j≤N+1 → Nonneg X (minus (pw X s j) (U j) id) := by
    intro j
    induction j with
    | zero =>
      intro _ x hx
      rw [a.seed]
      dsimp only [minus,pw,id]
      rw [Semiring.pow_zero]
      have := hx.2
      grind
    | succ i ih =>
      intro ni
      have j : i≤N := by omega
      have b := ((a.law i j).cut (le_of_lt p) q).edge hc hs y (ih (by omega))
      rw [←step] at b
      refine (b.start hc ?endpt).2 ?target
      case target =>
        dsimp only [minus]
        rw [z i j]
        grind
      intro t
      dsimp only [minus,pw] at t
      have := mul_le_mul_of_nonneg_left (u i j) (le_of_lt p)
      grind
  intro i ni
  have v := ((a.law i ni).cut (le_of_lt p) q).edge hc hs y (all i (by omega))
  rw [←step] at v
  obtain ⟨_,_,r,_⟩ := v.curvature
  have := rightDerivative hc p v.position r (all (i+1) (by omega))
    (by dsimp only [minus]; rw [z i ni]; grind)
  dsimp only [minus] at this
  grind

#print axioms Limb.admittance

end Arbor
