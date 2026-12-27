import WitnessSpectral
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

variable [Euclidean R] {u v' : C R} {J : J2 R}

def Entry (s Z : R) (z v : C R) (j : Nat) :=
  ∃ (f : Table R) (g : Map R) (x : YLow.Jet R) (b : R),
    High.Representation (Z^2) x f ∧ High.AtMost (Z^2) b x ∧ b≤4 ∧ f j s≤8 ∧
    PositiveExpansion g (fun _ t => (if j=2 then 2 else 1)*f j t) ∧ v=g z

structure PathJet (s Z : R) (z : C R) (J : J2 R) : Prop where
  value : Entry s Z z J.value 0
  first : Entry s Z z J.first 1
  second : Entry s Z z J.second 2

theorem Region.upper (h : Region a Z c u) :
    32 ≤ (sizeAt c u)^20 ∧ mag (u*u) ≤ (sizeAt c u)^20 := by
  have l := h.low.1
  have t := h.low.2.1
  have v := High.pow_mono (show 1≤sizeAt c u by grind) (show 1≤20 by omega)
  have w := High.pow_mono (show 1≤sizeAt c u by grind) (show 2≤20 by omega)
  have y := magNN u
  have := Count.product y y (show mag u≤sizeAt c u by grind) (show mag u≤sizeAt c u by grind)
  rw [magMul]
  constructor <;> grind

theorem coefficientCap (h : Region a Z c u) :
    16*2^64*(1+mag (u*u))^8 ≤ (sizeAt c u)^20 := by
  have l := h.low.1
  have t := h.low.2.1
  have v := magNN u
  have m := Count.product (show 0≤1+mag u by grind) (show 0≤1+mag u by grind) t t
  have b : 1+mag (u*u) ≤ (sizeAt c u)^2 := by rw [magMul]; grind
  have e := powWeak (show 0≤1+mag (u*u) by have := magNN (u*u); grind) b 8
  have q := Moments.pow_le (show (0:R)<1048576 by grind) l 4
  rw [Moments.pow_mul_exp] at e
  have p := Count.product (show (0:R)≤16*2^64 by grind)
    (High.pow_nn (show 0≤1+mag (u*u) by have := magNN (u*u); grind) 8)
    (show 16*2^64 ≤ (sizeAt c u)^4 by grind) e
  rw [←Semiring.pow_add] at p
  exact p

theorem Entry.bound (h : Region a Z c u) (e : Entry (a^2) Z (u*u) v' j) :
    Size (sizeAt c u^20) 1 1 v' := by
  obtain ⟨f,g,x,b,l,k,t,w,p,rfl⟩ := e
  have m := l.control sq_nonneg k t
  have z := p.bound (u*u)
  have s := m.poly j (a^2) _ sq_nonneg (magNN _) h.mag2
  have r := mul_le_mul_of_nonneg_left w
    (mul_nonneg (show (0:R)≤2^64 by grind)
      (High.pow_nn (show 0≤1+mag (u*u) by have := magNN (u*u); grind) 8))
  apply Size.mk
  apply le_trans _ (coefficientCap h)
  have := magNN (g (u*u))
  split at z <;> grind

theorem PathJet.bound (h : Region a Z c u) (q : PathJet (a^2) Z (u*u) J) :
    Bounded (sizeAt c u^20) 1 J :=
  ⟨q.value.bound h,q.first.bound h,q.second.bound h⟩

#print axioms PathJet.bound

end Witness
