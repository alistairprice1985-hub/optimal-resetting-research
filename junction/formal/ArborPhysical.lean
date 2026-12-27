import ArborSurvival
import ArborTail
import WitnessCertified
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

open Bridge Witness DiskProof
variable {m G : Table R} {W : Tree R} {P Q : Nat → Tree R}

structure Circuit (W : Tree R) (c b d e s : R) (G : Table R) (N : Nat) : Prop where
  data : ∃ P Q, Current c b d e s W P Q N ∧ Closed d e Q N ∧
    ∀ i, i≤N → G i s=(P (i+1)).back 0

theorem Circuit.nn (a : Circuit W c b d e s G N) (hc : CompleteUnit R)
    (hs : 0<s) (i : j≤N) : 0≤G j s := by
  obtain ⟨P,Q,p,q,r⟩ := a.data
  rw [r _ i]
  exact (p.positive hc hs q (j+1) (by omega)).2.2.1 0 ⟨le_refl _,(p.back _ i).length⟩

structure Local (m : Table R) (K c s : R) : Prop where
  mean : ∀ r, 0<r → r≤s → 0 < m 0 r
  transfer : ∀ r, 0<r → r≤s →
    ∃ (a : R) (P S Cₐ Sₐ Sc u v : YLow.Jet R),
      a ≤ 1 ∧ YLow.Offset K P ∧ YLow.Segment K 1 S ∧ YLow.Segment K 1 Cₐ ∧
      YLow.Segment K a Sₐ ∧ YLow.Segment K c Sc ∧
      Admittance r u ∧ YLow.Spatial K u ∧ Admittance r v ∧ YLow.Spatial K v ∧
      YLow.mean r P S (YLow.times Cₐ Sc) (YLow.times Sₐ Sc) u v = jet m r

structure LowModel (W : Tree R) (c b d e s K : R) (m G : Table R) (n : Nat) : Prop where
  length : b+c=1
  cutoff : 32000*K*s=1
  path : Local m K c s
  renewal : Moments.Renewal m G
  deriv : Moments.Ladder G (n+1)
  circuit : ∀ t, 0<t → t≤s → Circuit W c b d e t G (n+1)
  slow : Mode d s W.back ∨ Mode e s W.side

theorem LowModel.physical (h : LowModel W c b d e s K m G n)
    (hc : CompleteUnit R) (hk : 1≤K) : ∃ X, PhysicalLow m G n s K c X := by
  have y := h.cutoff
  have hs : 0<s := by
    by_cases q : 0<s
    · exact q
    have := mul_nonneg (show 0≤K by grind) (show 0≤ -s by grind)
    grind
  obtain ⟨P,Q,p,q,r⟩ := (h.circuit s hs (le_refl _)).data
  obtain ⟨X,x,l,u⟩ := p.low hc hs q h.length h.slow
  have k := mul_le_mul_of_nonneg_left l (show 0≤32000*K by grind)
  have cap : X*X ≤ 512000*K := by
    have j := congrArg (fun a => a*X^2) y
    grind
  have b0 := (p.bridge _ (Nat.zero_le _)).length
  have a0 := (p.trunk _ (Nat.zero_le _)).length
  have := h.length
  refine ⟨X,⟨le_of_lt x,cap⟩,y,⟨a0,by grind⟩,h.renewal,h.deriv,
    fun _ i _ t j => (h.circuit _ t j).nn hc t i,h.path.mean,h.path.transfer,
    quadrature hs x ?_⟩
  intro i j
  rw [r _ (by omega)]
  exact u _ (by omega)

#print axioms LowModel.physical

end Arbor
