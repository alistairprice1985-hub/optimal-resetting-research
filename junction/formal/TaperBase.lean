import TaperDesign
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge Moments
namespace Optical.Taper
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {r s t x y z a b c d e h u v w A B C D E H K L M X Y Z δ α β γ : R}
variable {j i n m k N : Nat} {f g q F G : R → R} {S : R → Prop} {p l τ : Nat → R}

theorem Edge.zero (h : Edge p C A) : Edge p 0 (A+norm C) := by
  constructor
  · rw [show p 0-0=(p 0-C)+C by grind];exact le_trans (triangle _ _) (plus h.init (le_refl _))
  intro i;have :=h.diff i;have :=normNN C;grind

theorem Edge.scale (h : Edge p 0 A) (i : 0≤z) : Edge (fun j => z*p j) 0 (z*A) := by
  have k (x : R) (e : norm x≤A) : norm (z*x)≤z*A := by
    rw [normMul,normPos i];exact mul_le_mul_of_nonneg_left e i
  constructor
  · rw [show z*p 0-0=z*(p 0-0) by grind];exact k _ h.init
  intro j
  rw [show z*p (j+1)-z*p j=z*(p (j+1)-p j) by grind];exact k _ (h.diff j)

theorem blueprintTwo (hk : 0<k) (l : ∀ y,S y → y≤1)
    (a : Nodes S δ τ (2*k)) (h : Book S δ (2*k) f H) (s : 16*H≤1) (w : 0<z) :
    ∃ p : Nat → R,stop (2*(2*k)) p ∧ Edge p 0 (32*z) ∧ ∀ y,S y →
      ∃ X, z≤2*X ∧ (0≤y → X≤z*(6+8*((2*k:Nat):R))) ∧ z*(1+y+f y)=(1-y)^2*read p (2*(2*k)) y+chain τ (2*k) y*X := by
  obtain ⟨p,b,e,m⟩:=design hk l a h s
  have v : 2*(2*k)=2*k+2*k := by omega
  rw [v]
  have i:=e.zero
  rw [minus,normPos (show (0:R)≤1 by grind)] at i
  refine ⟨fun j => z*p j,?_,?_,?_⟩
  · intro j q;have := b j q;grind
  · have lo:=a.small
    have j:=(i.loose (B:=32) (by grind)).scale (le_of_lt w)
    exact j.loose (by grind)
  intro y r
  obtain ⟨X,x,u,g⟩:=m y r
  refine ⟨z*X,by have := mul_le_mul_of_nonneg_left x (le_of_lt w);grind,fun l => mul_le_mul_of_nonneg_left (u l) (le_of_lt w),?_⟩
  rw [readScale]
  have e:=congrArg (fun v => z*v) g
  dsimp only at e
  grind

theorem blueprint (hk : 0<k) (l : ∀ y,S y → y≤1)
    (a : Nodes S δ τ (2*k)) (h : Book S δ (2*k) f H) (s : 16*H≤1) (w : 0<z) :
    ∃ p : Nat → R,stop (2*(2*k)) p ∧ Edge p 0 (32*z) ∧ ∀ y,S y →
      ∃ X, z≤2*X ∧ z*(1+y+f y)=(1-y)^2*read p (2*(2*k)) y+chain τ (2*k) y*X := by
  obtain ⟨p,b,c,u⟩:=blueprintTwo hk l a h s w
  refine ⟨p,b,c,?_⟩
  intro y r
  obtain ⟨X,x,_,e⟩:=u y r
  exact ⟨X,x,e⟩

#print axioms blueprint
#print axioms blueprintTwo

end Optical.Taper
