import BridgeEnergy
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof
namespace Bridge
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

variable {m g : Nat → R → R} {h L : R}

structure PhysicalLow (m g : Nat → R → R) (n : Nat) (h K c L : R) : Prop where
  length : 0 ≤ L ∧ L*L ≤ 512000*K
  cutoff : 32000*K*h=1
  geo : 0 ≤ c ∧ c ≤ 1
  renewal : Moments.Renewal m g
  deriv : Moments.Ladder g (n+1)
  nonneg : ∀ j, j≤n+1 → ∀ t, 0<t → t≤h → 0≤g j t
  mean : ∀ r, 0<r → r≤h → 0 < m 0 r
  transfer : ∀ r, 0<r → r≤h →
    ∃ (a : R) (P S Cₐ Sₐ Sc u v : YLow.Jet R),
      a ≤ 1 ∧ YLow.Offset K P ∧ YLow.Segment K 1 S ∧ YLow.Segment K 1 Cₐ ∧
      YLow.Segment K a Sₐ ∧ YLow.Segment K c Sc ∧
      Admittance r u ∧ YLow.Spatial K u ∧ Admittance r v ∧ YLow.Spatial K v ∧
      YLow.mean r P S (YLow.times Cₐ Sc) (YLow.times Sₐ Sc) u v = jet m r
  tail : ∃ (I : Nat → (R → R) → R) (q e : R → R),
    (∀ t, 0 ≤ t → c*e t ≤ (1+L)*q t) ∧
    (∀ j, j≤n → ∀ f h, (∀ t, 0 ≤ t → f t ≤ h t) → I j f ≤ I j h) ∧
    (∀ j, j≤n → ∀ (t : R) f, I j (fun y => t*f y) = t*I j f) ∧
    (∀ j, j≤n → I j q = g j h) ∧ 2*h*I 0 e = 1 ∧
    (∀ j, j<n → 2*h*I (j+1) e = I j e)

theorem PhysicalLow.small (l : PhysicalLow m g n h K c L) (hk : 1 ≤ K) :
    Count.SmallRates m g n h K c L := by
  refine ⟨l.length.1,l.length.2,l.deriv,l.nonneg,l.renewal,?_,?_,?_⟩
  · intro t p e
    have v := l.mean t p e
    have d := l.renewal t p
    have q := l.nonneg 0 (by omega) t p e
    by_cases z : g 0 t=0
    · rw [z]; grind
    apply (mul_lt_mul_iff_of_pos_left v).mp
    rw [d,Semiring.mul_zero]
    grind
  · apply Moments.lowDataFromTests
    intro r p e
    obtain ⟨a,P,S,Cₐ,Sₐ,Sc,u,v,w,q,b,d,j,y,⟨_,_,m1⟩,l1,⟨_,_,m2⟩,l2,z⟩ := l.transfer r p e
    have k := l.cutoff
    have := mul_le_mul_of_nonneg_left e (show 0≤K by grind)
    exact ⟨⟨hk,le_of_lt p,by grind,l.geo.1,l.geo.2⟩,
      a,P,S,Cₐ,Sₐ,Sc,u,v,w,q,b,d,j,y,m1.spectral p,l1,m2.spectral p,l2,z⟩
  intro j hj
  obtain ⟨I,q,e,w,u,v,x,y,z⟩ := l.tail
  exact Moments.fromSurvival (I:=I) l.cutoff w (u j hj) (v j hj) (x j hj) y
    (fun i hi => z i (by omega))

#print axioms PhysicalLow.small

end Bridge
