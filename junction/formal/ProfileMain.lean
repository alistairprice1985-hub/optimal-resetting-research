import ProfileRows
import OpticJoinFinal
import BernMain
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Bridge
namespace Optical
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y K : R} {n k j i m : Nat}
  {p q : Nat → R} {u v z U V W : C R}
open Short.RI Short.Vol Brouwer

namespace Cells
variable {A : (Nat → R) → Prop} {P : (Nat → R) → Nat → R}
  {F : (Nat → R) → Stage R} {a₁ b₁ c₁ T U₁ : (Nat → R) → R}
  {f g : R → R} {V₁ : (Nat → R) → R → R}



def planned (p : Nat → R) (m : Nat) (d y t : R) (k : Nat) :=
  rows (grid p m) m y t 1 (first p m d y) k

theorem installedScalar (hc : CompleteUnit R) (hx : 0<X) (g : 0<B)
    (i : 0<y) (j : y≤1) (e : t*y=1)
    (h : ∀ l, Scalar n A (fun p => P p l))
    (s : ∀ p, A p → Installed (P p) m d y t k B X K (planned (P p) m d y t k)) (l : Inside X x) :
    Scalar n A (fun p => I (profile B (planned (P p) m d y t k)) x) := by
  have b := Bank.seed h (fun p a => (s p a).plan)
  have v := b.firstScalar (le_of_lt i) j (h 0) d
  refine rowsScalar hc hx g i j e k zero_lt_one b v (fun p a => (s p a).plan.start)
    (Scalar.const x) (fun _ _ => l) ?_ (fun p a => (s p a).arm.speed.variation.restrict l.2)
  intro p a J r
  have c := (s p a).certificate
  have u := c.clock J r
  refine ⟨c.structureOK.2.length J r,u.1,?_⟩
  intro x g
  have w := (c.bounds J r x g.1 g.2).2
  exact ⟨u.2.1 x g,by grind⟩

end Cells
end Optical

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Bridge Moments
namespace Optical.Join
open Optical.Taper Optical.Lattice
open Short.RI Short.Vol
attribute [local instance] Semiring.natCast
set_option maxHeartbeats 1800000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {d s z L B X K D ε : R}
variable {n : Nat} {E : R → R}

/-- Choose the installed family explicitly, preserving primitive continuity through
    parameter-dependent jumps of the speed. -/
theorem Grid.placeContinuous (G : Grid E n z d s L ε) (hc : CompleteUnit R)
    (dl : 1≤D) (du : D≤2) (xl : E (2*s)≤X) (bl : 1≤B)
    (lo : 4≤B*(E (-2*s))^2) (hi : 1024*B≤K) :
    ∃ F : Family G D X B K, ∀ x, Inside X x →
      Brouwer.Scalar (2*n) (Deck (2*n) (64*z)) (fun p => I (profile B (F.js p)) x) := by
  classical
  have e := G.setup.exp
  have r := G.step
  have t : 1≤E (2*(G.h*d)) := le_trans (by rw [e.zero];exact le_refl _) (e.mono (x:=0) (by grind))
  have y : E (-2*(G.h*d))≤1 := le_trans (e.mono (y:=0) (by grind)) (by rw [e.zero];exact le_refl _)
  let P := fun p => synth G.a (mask d p) (2*n+1)
  let js := fun p => Cells.planned (P p) G.N D (E (-2*(G.h*d))) (E (2*(G.h*d))) G.k
  have q (p) (i : Deck (2*n) (64*z) p) :
      Installed (P p) G.N D (E (-2*(G.h*d))) (E (2*(G.h*d))) G.k B X K (js p) := by
    have g := covered i (le_of_lt G.setup.dp) G.d1 G.hn G.zp
    have u := ready hc G.setup.clock g G.tiny (show 2≤3*D by grind) du (e.pos _) y G.N
    exact u.explicitInstall hc t G.inv G.k (by rw [G.power];exact xl) bl
        (by rw [G.power];exact lo) hi
  have h (i : Nat) : Brouwer.Scalar (2*n) (Deck (2*n) (64*z)) (fun p => P p i) :=
    Lattice.continuous (P:=fun p=>mask d p) G.a
      (fun j _=>maskContinuous (2*n) (64*z) d j) i
  exact ⟨⟨js,q,fun p hp => Classical.choice (solverExists (q p hp).arm)⟩,
    fun _ l => Cells.installedScalar hc (lt_of_lt_of_le (e.pos _) xl)
      (show 0<B by grind) (e.pos _) y G.inv h q l⟩

#print axioms Grid.placeContinuous
end Optical.Join

