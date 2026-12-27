import ArborJet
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

open Bridge DiskProof
variable {m : Table R} {w₀ w₁ w₂ : R → R} {φ : R → R} {ν τ : Nat → R}

structure Path (w₁ w₂ : R → R) (d e K : R) (m : Table R) (r b : R) : Prop where
  formula : ∃ a z u v P x y, Bridge.Segment r a u ∧ Bridge.Segment r z v ∧ b=a+z ∧
    0 < P.v ∧ (High.fullC u v).v=1+r*P.v ∧ (High.fullC u v).d=P.v+r*P.d ∧
    Reflector w₁ d K r x ∧ Reflector w₂ e K r y ∧
    jet m r = YLow.mean r P (High.fullS u v) (High.via u v) (High.both u v) x y

theorem Path.realData (h : Path w₁ w₂ d e K m r b) (p : 0<r) : RealData m r b := by
  obtain ⟨a,z,u,v,P,x,y,q,t,l,j,f,g,A,B,d⟩ := h.formula
  exact ⟨a,z,u,v,P,x,y,q,t,l,j,f,g,(A.checked p).1,(B.checked p).1,d⟩

structure Geometry (w₀ w₁ w₂ : R → R) (b c d e K : R) (m : Table R) : Prop where
  floor : Density 1 w₀ ∧ Density d w₁ ∧ Density e w₂
  ceiling : (∀ x, Inside 1 x → w₀ x≤K) ∧ (∀ x, Inside d x → w₁ x≤K) ∧
    (∀ x, Inside e x → w₂ x≤K)
  lengths : 0≤b ∧ 0<c ∧ b+c=1 ∧ 0≤d ∧ 0≤e
  expected : ∀ r, 0<r → Mean w₀ w₁ w₂ b c d e r (m 0 r)

def Channel [Euclidean R] (w₁ w₂ : R → R) (b c d e K Z A D : R)
    (m : Table R) (n : Nat) :=
  ∃ (s a : R) (F : Map R) (k : Nat),
    32000*K*s=1 ∧ LocalPath w₁ w₂ d e K b c s m ∧ ((k+13:Nat):R)≤A*D ∧
    ((Mode d (K⁻¹*a^2) w₁ ∧ Allowed d K k ∧ MainData m F K Z a A n k) ∨
      (Mode e (K⁻¹*a^2) w₂ ∧ Allowed e K k ∧ ∃ S, RemoteData m S F K Z a A e w₂ n k))

theorem Geometry.slow [Euclidean R] (p : Geometry w₀ w₁ w₂ b c d e K m)
    (hc : CompleteUnit R) (q : Channel w₁ w₂ b c d e K Z A D m n) : SlowInput m n K Z A D := by
  obtain ⟨s,a,F,k,h,l,t,y⟩ := q
  obtain ⟨v,u,w⟩ := p.floor
  obtain ⟨i,j,r,o,f⟩ := p.lengths
  exact ⟨_,c,b,d,e,s,a,F,k,problemOfSpeed hc v i j r u w o f h p.expected l,t,y⟩

def Crossing [Euclidean R] (w₁ w₂ : R → R) (b c d e r K Z A D : R)
    (m : Table R) (n : Nat) :=
  ∃ q, Reference q (Z^2) (m 0 r) ∧ Raw q (Z^2) n ∧
    (∀ t, 0<t → mean q (real (K*t))=real (m 0 t)) ∧
    (Blocks q A D ∨ Channel w₁ w₂ b c d e K Z A D m n)

theorem count (hc : CompleteUnit R) (hk : 1≤K) (ha : 12800≤A) (hd : 1≤D)
    (geom : Geometry w₀ w₁ w₂ b c d e K m)
    (s : SpectrumData K ν φ) (path : ∀ r, 0<r → Path w₁ w₂ d e K m r (φ r))
    (der : Moments.Ladder m (n+1)) (roots : Moments.Roots (Moments.Stationary m) n t τ)
    (input : ∀ [Euclidean R], ∀ r Z, 0<r → 1≤K*r → r≤384 → 2*φ r=3 →
      Z^2=K*r → 1≤Z → Crossing w₁ w₂ b c d e r K Z A D m n) :
    (n:R)^4 ≤ 1000000000000000*A^12*K*D^2 := by
  apply Witness.certified hc hk ha hd s (fun r p => (path r p).realData p) der roots
  intro _ r Z p l h j q z
  obtain ⟨v,a,y,k,g⟩ := input r Z p l h j q z
  refine ⟨v,a,y,k,?_⟩
  rcases g with u|u
  · exact Or.inl u
  exact Or.inr ((geom.slow hc u).reduce hc hk)

#print axioms count

end Arbor
