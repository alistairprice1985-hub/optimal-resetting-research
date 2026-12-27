import OpticJoinGrid
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Bridge Moments
namespace Optical.Join
open Optical.Taper Optical.Lattice
open Short.RI Short.Vol
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y z w r h l L B X K D ε γ : R}
variable {n k j i m N : Nat} {p q : Nat → R} {E : R → R} {u v U V : C R}
noncomputable def Grid.place (G : Grid E n z d s L ε) (hc : CompleteUnit R)
    (dl : 1≤D) (du : D≤2) (xl : E (2*s)≤X) (bl : 1≤B)
    (lo : 4≤B*(E (-2*s))^2) (hi : 1024*B≤K) : Family G D X B K := by
  classical
  have e := G.setup.exp
  have r := G.step
  have t : 1≤E (2*(G.h*d)) := le_trans (by rw [e.zero];exact le_refl _) (e.mono (x:=0) (by grind))
  have y : E (-2*(G.h*d))≤1 := le_trans (e.mono (y:=0) (by grind)) (by rw [e.zero];exact le_refl _)
  have ex (p : Nat → R) : ∃ js : List (Tile R), ∀ _hp : Deck (2*n) (64*z) p,
      Installed (synth G.a (mask d p) (2*n+1)) G.N D (E (-2*(G.h*d))) (E (2*(G.h*d))) G.k B X K js := by
    by_cases i : Deck (2*n) (64*z) p
    · have g := covered i (le_of_lt G.setup.dp) G.d1 G.hn G.zp
      have u := ready hc G.setup.clock g G.tiny (show 2≤3*D by grind) du (e.pos _) y G.N
      obtain ⟨js,j⟩ := u.install hc t G.inv G.k (by rw [G.power];exact xl) bl
        (by rw [G.power];exact lo) hi
      exact ⟨js,fun _=>j⟩
    exact ⟨[],fun hp=>False.elim (i hp)⟩
  exact ⟨fun p=>Classical.choose (ex p),fun p=>Classical.choose_spec (ex p),
    fun p hp=>Classical.choice (solverExists (Classical.choose_spec (ex p) hp).arm)⟩
#print axioms Grid.place
end Optical.Join
