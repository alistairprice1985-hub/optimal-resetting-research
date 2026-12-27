import StoppedStride

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace Stopped
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e r s t u v x y z h l B C D X Y K L M α β γ δ ε η τ : R} {i j k n m : Nat}
variable {f g F G S : R → R}
open Short.Vol Short.RI Arbor
variable {W U V H J T Z A A₀ A₁ X₀ X₁ : Arbor.Tree R}
variable {P Q : Nat → Arbor.Tree R}
variable {ρ : R → R} {N : Ultra R}
variable {D₀ : Frame c b d e r W}

inductive Spot (c b d e : R) where
| trunk (x:R) (p:Inside c x)
| bridge (x:R) (p:Inside b x)
| back (x:R) (p:Inside d x)
| side (x:R) (p:Inside e x)

def Spot.get (q : Spot c b d e) (U : Arbor.Tree R) := match q with
  | .trunk x _ => U.trunk x
  | .bridge x _ => U.bridge x
  | .back x _ => U.back x
  | .side x _ => U.side x

theorem Spot.mixAt (q : Spot c b d e) (a:R) (U V : Arbor.Tree R) :
    q.get (mix a U V)=q.get U+a*q.get V := by cases q <;>rfl

theorem Spot.feedAt (q : Spot c b d e) (s r:R) (U : Arbor.Tree R) :
    q.get (feed s r U)=(s-r)*q.get U+r*U.back 0 := by cases q <;>rfl

def Close (c b d e B:R) (U V : Arbor.Tree R) :=
  ∀ q : Spot c b d e, -B≤q.get U-q.get V ∧ q.get U-q.get V≤B

theorem Size.atSpot (a : Size c b d e B U) (q : Spot c b d e) :
    -B≤q.get U ∧ q.get U≤B := by
  cases q with
  | trunk x p => exact a.t x p
  | bridge x p => exact a.j x p
  | back x p => exact a.k x p
  | side x p => exact a.a x p

theorem ofSpot (a : ∀ q : Spot c b d e, -B≤q.get U ∧ q.get U≤B) :
    Size c b d e B U :=
  ⟨fun x p => a (.trunk x p),fun x p => a (.bridge x p),
   fun x p => a (.back x p),fun x p => a (.side x p)⟩

theorem Close.size (l : Close c b d e B U V) :
    Size c b d e B (mix (-1) U V) := by
  apply ofSpot
  intro q
  rw [q.mixAt]
  have := l q;grind

theorem closed (l : Size c b d e B (mix (-1) U V)) : Close c b d e B U V := by
  intro q
  have := l.atSpot q
  rw [q.mixAt] at this
  grind

theorem Close.weaken (l : Close c b d e B U V) (i : B≤C) : Close c b d e C U V :=
  fun q => by have := l q;grind

theorem Close.flip (l : Close c b d e B U V) : Close c b d e B V U :=
  fun q => by have := l q;grind

theorem Close.chain (l : Close c b d e B U V) (i : Close c b d e C V T) :
    Close c b d e (B+C) U T := fun q => by have := l q;have := i q;grind

theorem identical (h : U=V) (p : 0≤B) : Close c b d e B U V :=
  fun q => by rw [h];grind

theorem Track.contract (p : Track c b d e h⁻¹ r W P) (q : Track c b d e h⁻¹ r W Q)
    (v : Clock d r h) (l : 0≤B) (a : Close c b d e B (P 0) (Q 0)) (n : Nat) :
    Close c b d e B (P n) (Q n) :=
  closed ((p.mixIn q v.hc (-1)).bounded v l a.size n)

def Steps (c b d e C h:R) (P:Nat → Arbor.Tree R) :=
  ∀ i, Close c b d e (C*h) (P (i+1)) (P i)

theorem Steps.axis (s₀ : Steps c b d e C h P) (i:Nat) :
    Close c b d e (C*((i:R)*h)) (P i) (P 0) := by
  induction i with
  | zero => exact identical rfl (by grind)
  | succ i ih => exact ((s₀ i).chain ih).weaken (by rw [Semiring.natCast_succ];grind)

theorem Shape.steps (p : Shape c b d e U V J) (D₀ : Frame c b d e r W) :
    ∃ M,0<M ∧ ∀ h,Clock d r h → Steps c b d e M h (D₀.seq U h) := by
  obtain ⟨i,j⟩:=p.reg D₀.comp
  obtain ⟨B,m,w⟩:=boundedTree i
  obtain ⟨C,l,k⟩:=boundedTree j
  have a:=mul_nonneg (mul_nonneg (show (0:R)≤2 by grind) D₀.charge) (le_of_lt m)
  have u : 0<C+2*r*B:=by grind
  refine ⟨_,u,?_⟩
  intro h v
  have z:=D₀.walk _ i h v
  obtain ⟨_,q⟩:=z 0
  rw [D₀.start] at q
  intro n
  apply z.shift.contract z v (le_of_lt (mul_pos u v.pos)) _ n
  rw [D₀.start]
  exact closed (p.bound q v (le_of_lt l) w k (le_of_lt m))

end Stopped
