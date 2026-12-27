import OpticGain
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Bridge
namespace Optical
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y : R} {n k j i : Nat}
  {p q : Nat → R} {u v z U V W : C R}
def negShift (p : Nat → R) : Nat → R
  | 0 => 0
  | i+1 => -p i
theorem flipVal (p : Nat → R) (n : Nat) (z : C R) :
    valP (fun i => -p i) n z=real 0-valP p n z ∧ cost (fun i => -p i) n=cost p n := by
  induction n generalizing p with
  | zero => simp only [valP,cost];exact ⟨by apply Bridge.ext <;> simp <;> grind,True.intro⟩
  | succ n ih =>
    obtain ⟨i,j⟩ := ih (drop p)
    have u : norm (-p 0)=norm (p 0) := by
      unfold norm
      rw [show real (-p 0)=real 0-real (p 0) by apply Bridge.ext <;> simp <;> grind,Pole.magNeg]
    rw [valP,valP,cost,cost]
    have k : drop (fun i => -p i)=(fun i => -drop p i) := rfl
    rw [k,i,j,u]
    exact ⟨by apply Bridge.ext <;> simp <;> grind,rfl⟩

def initial (p : Nat → R) (s : R) : Stage R := ⟨negShift p,p,2*s⟩
def packet (p : Nat → R) (n : Nat) (z : C R) := z*valP p n z
theorem seed (e : stop n p) (h : 3≤4*s) (m : 1024*cost p n≤1) :
    (initial p s).Good n := by
  have k : (initial p s).budget n=2*cost p n := by
    change norm 0+cost (fun i => -p i) n+cost p (n+1)=_
    rw [normPos (le_refl _),(flipVal p n (real 0)).2,(extensionP e (real 0)).1]
    grind
  refine ⟨?_,e.weaken,by rw [k];change 1+2*(2*cost p n)≤2*s;grind,by rw [k];grind⟩
  intro i l
  cases i with
  | zero => omega
  | succ i => change -p i=0;rw [e i (by omega)];grind

theorem startEq (e : stop n p) (h : (initial p s).Good n) (t : mag z≤1) :
    real s*gain ((initial p s).reflect n z)=real s+packet p n z := by
  let Q := (initial p s).reflect n z
  have j : Q*(real (2*s)+packet p n z)=real 0-packet p n z := by
    have i := h.eq t
    change Q*(real (2*s)+z*valP p (n+1) z)=real 0+z*valP (fun i => -p i) n z at i
    rw [(extensionP e z).2,(flipVal p n z).1] at i
    unfold packet
    rw [i];apply Bridge.ext <;> simp <;> grind
  have l : 2*mag Q≤1 := by have i := h.smallR t;have := h.small;unfold Q;grind
  apply Pole.cancel (q:=real 1+Q) (by have := denominator l;grind)
  change real s*gain Q*(real 1+Q)=_
  rw [show real s*gain Q*(real 1+Q)=real s*(gain Q*(real 1+Q)) by apply Bridge.ext <;> simp <;> grind,gainEq l]
  have a := congrArg C.re j
  have b := congrArg C.im j
  apply Bridge.ext <;> simp only [addRe,addIm,subRe,subIm,mulRe,mulIm,realRe,realIm] at a b ⊢ <;> grind
#print axioms startEq
end Optical
