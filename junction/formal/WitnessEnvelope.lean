import WitnessEntry
import WitnessExpansion
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof
open Bridge
namespace Witness
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

variable {N i j : Nat} {L M X Y E W α β : R}

variable [Euclidean R] {u v' : C R} {f : Map R} {G : Table R}

structure Components (a Z c : R) (z u : C R) : Prop where
  data : ∃ S V W x y, PathJet (a^2) Z (z*z) S ∧
    PathJet (a^2) Z (z*z) V ∧ PathJet (a^2) Z (z*z) W ∧
    ArmJet (a^2) (z*z) x ∧ ArmJet (a^2) (z*z) y ∧
    ((∃ P, PathJet (a^2) Z (z*z) P ∧ u=derivative (z*z) P S V W x y) ∨
      ∃ α b, 0≤α ∧ α≤1 ∧ Expansion (sizeAt c z^20) (a^2) (z*z) b ∧
        u=b+real α*correction (z*z) S V W x y)

theorem Components.bound (h : Components a Z c u v') (r : Region a Z c u) :
    mag v' ≤ c^380*(1+mag u)^380 := by
  obtain ⟨S,V,W,x,y,s,b,d,l,t,e⟩ := h.data
  have q : ProductJets (sizeAt c u^20) (u*u) S V W x y :=
    ⟨r.upper.2,s.bound r,b.bound r,d.bound r,l.bound r,t.bound r⟩
  have p := r.upper.1
  have j : Size (sizeAt c u^20) 19 1 v' := by
    rcases e with ⟨P,g,rfl⟩|⟨α,w,m,n,v,rfl⟩
    · exact (q.direct p (g.bound r)).up (by grind) (by omega)
    exact q.side p v.squareSum m n
  unfold Size sizeAt at j
  rw [Semiring.mul_one,Moments.pow_mul_exp,Moments.pow_mul_base] at j
  exact j

structure Growth (f : Map R) (Z a A E c : R) (n N p : Nat) : Prop where
  scale : 0<a ∧ a≤Z ∧ a≤1
  big : 1048576≤c ∧ 1≤a^2*c ∧ 64≤a*c
  cost : 0<E ∧ (c^380)^2≤2^p*E^2 ∧ (p:R)≤A
  smooth : ∀ z, Slit z → Germ (n+3) f z
  center : Germ (N+3) f (real (a^2))
  data : ∀ z : C R, a≤4*z.re → mag z≤2*Z → Components a Z c z (f (z*z))

theorem Growth.envelope (h : Growth f Z a A E c n N p) (ha : 12800≤A) :
    Envelope f Z a A E (c^380) n N 380 p := by
  obtain ⟨w,q,v⟩ := h.big
  refine ⟨h.scale,⟨Moments.power_pos (by grind) _,h.cost.1⟩,
    ⟨h.cost.2.1,h.cost.2.2,?_⟩,h.smooth,h.center,?_⟩
  · simp only [Semiring.natCast_eq_ofNat 380]
    grind
  intro z i j
  exact (h.data z i j).bound ⟨h.scale.1,i,j,w,q,v⟩

structure Background (G : Table R) (s B : R) (N : Nat) : Prop where
  data : ∃ f C, Shape f s N ∧ (∀ x, 0<x → (f (real x)).re=G 0 x) ∧
    32≤C ∧ C^11≤B ∧ ∀ z, mag z ≤ 13*s → Expansion C s z (f z)

theorem Background.wide (h : Background G s B N) : WideBound G s B N := by
  obtain ⟨f,C,k,e,b,v,d⟩ := h.data
  refine ⟨f,k,e,?_⟩
  intro z p
  have t := (d z p).squareSum.bound b
  unfold Size at t
  rw [Semiring.mul_one] at t
  exact le_trans t v

#print axioms Growth.envelope

end Witness
