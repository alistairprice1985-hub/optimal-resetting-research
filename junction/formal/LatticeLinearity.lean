import LatticeStage
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge DiskProof Moments
namespace Optical.Lattice
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y γ : R} {n k j i m N : Nat}
  {p q f g : Nat → R} {u v z U V W : C R}

theorem linear (a b c : R) (p q : Nat → R) (m k : Nat) :
    wave a (fun i => b*p i+c*q i) m k=b*wave a p m k+c*wave a q m k := by
  induction m generalizing p q k with
  | zero => simp only [wave];grind
  | succ m ih =>
    have h : drop (fun i => b*p i+c*q i)=(fun i => b*drop p i+c*drop q i) := rfl
    simp only [wave,h]
    induction k with
    | zero => simp only [sectionAt,ih];grind
    | succ k i => simp only [sectionAt,i,ih];grind

theorem minus (a : R) (p q : Nat → R) (m k : Nat) :
    wave a (fun i => p i-q i) m k=wave a p m k-wave a q m k := by
  rw [show (fun i => p i-q i)=(fun i => 1*p i+(-1)*q i) by funext i; grind,linear];grind

theorem extend (a : R) (hp : stop m p) : wave a p (m+1)=wave a p m := by
  induction m generalizing p with
  | zero =>
    funext k
    rw [wave,wave,wave,hp 0 (le_refl _)]
    induction k with
    | zero => rw [sectionAt];grind
    | succ k ih => rw [sectionAt,ih];grind
  | succ m ih =>
    rw [wave,ih hp.dropUp]
    rfl

theorem head (a : R) (hp : stop m p) :
    wave a p m 0=p 0+a*wave a (drop p) m 0 := by
  rw [←extend a hp,wave,sectionAt]

theorem step (a : R) (hp : stop m p) (k : Nat) :
    wave a p m (k+1)-a*wave a p m k=a*wave a (drop p) m (k+1)-wave a (drop p) m k := by
  rw [←extend a hp];exact synthStep _ _ _ _

def weight (a : R) (p : Nat → R) (i : Nat) :=
  ((i+1:Nat):R)*p (i+1)-a*(i:R)*p i

theorem weightHead (a : R) (p : Nat → R) : weight a p 0=drop p 0 := by
  unfold weight drop; rw [Semiring.natCast_zero,Semiring.natCast_one];grind

theorem weightDrop (a : R) (p : Nat → R) (m k : Nat) :
    wave a (drop (weight a p)) m k=wave a (weight a (drop p)) m k+
      (wave a (drop (drop p)) m k-a*wave a (drop p) m k) := by
  have v : drop (weight a p)=(fun i => 1*weight a (drop p) i+
      1*(1*drop (drop p) i+(-a)*drop p i)) := by
    funext i; unfold drop weight; rw [Semiring.natCast_succ,Semiring.natCast_succ];grind
  rw [v,linear,linear];grind

#print axioms weightDrop

end Optical.Lattice
