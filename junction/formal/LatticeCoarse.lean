import LatticeResidue
import BridgeSeriesOps
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge DiskProof Moments
namespace Optical.Lattice
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y γ : R} {n k j i m N : Nat}
  {p q f g : Nat → R} {u v z U V W : C R}

theorem evalZero (p : Nat → R) (h : ∀ i,p i=0) (N : Nat) (z : C R) :
    valP p N z=real 0 := by
  induction N generalizing p with
  | zero => rfl
  | succ N ih =>
    rw [valP,h,ih (drop p) (fun i => h (i+1))]
    apply Bridge.ext <;> simp <;> grind

theorem coarse (l : norm a<1) (q : mag z≤1) (p : Nat → R) (m : Nat) :
    ∃ t,0<t ∧ ∀ N,mag (valP p m (delayMap a z)-valP (synth a p m) (N+1) z) ≤ t*(mag z)^N := by
  induction m generalizing p with
  | zero =>
    refine ⟨1,zero_lt_one,?_⟩
    intro N
    have h : ∀ i,synth a p 0 i=0 := by
      intro i;cases i <;> simp only [synth,trim,wave] <;> grind
    rw [valP,evalZero _ h,magIdent,Semiring.one_mul]
    exact High.pow_nn (magNN _) _
  | succ m ih =>
    obtain ⟨t,i,j⟩ := ih (drop p)
    obtain ⟨b,k,w⟩ := waveCap l (drop p) m
    refine ⟨t+2*b,by grind,?_⟩
    intro N
    have y := Ydisk l q
    have d : mag (delayMap a z-real a)≤2 := le_trans (magSub _ _) (by unfold norm at l;grind)
    have u := cprod y (j N)
    have v := cprod d (cprod (le_refl (mag (pow z N))) (w N))
    rw [magPow] at v
    have g := cnorm u v
    have e := stageRemainder l q (p 0) (wave a (drop p) m) N
    change real (p 0)+delayMap a z*valP (synth a (drop p) m) (N+1) z-
      valP (synth a p (m+1)) (N+1) z=_ at e
    rw [←e,show ∀ e f g b c:C R,e*(f-g)+(b+e*g-c)=b+e*f-c by
      intros;apply Bridge.ext <;> simp <;> grind] at g
    rw [valP]
    exact le_trans g (by grind)

#print axioms coarse

end Optical.Lattice
