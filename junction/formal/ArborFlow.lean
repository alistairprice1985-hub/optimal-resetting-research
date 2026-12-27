import ArborTree
import ArborStep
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

variable {U V H G W : Tree R} {P Q : Nat → Tree R}

def sub (A : R) (U H : Tree R) : Tree R :=
  ⟨minus A U.trunk H.trunk,minus A U.bridge H.bridge,
    minus A U.back H.back,minus A U.side H.side⟩

theorem Joined.sub (h : Joined c b U V) (t : Joined c b H G) (A : R) :
    Joined c b (Arbor.sub A U H) (Arbor.sub A V G) := by
  obtain ⟨⟨_,_⟩,_,_,_⟩ := h
  obtain ⟨⟨_,_⟩,_,_,_⟩ := t
  constructor <;> dsimp only [Arbor.sub,minus] <;> grind

structure Current (c b d e s : R) (W : Tree R) (P Q : Nat → Tree R) (N : Nat) : Prop where
  seed : P 0=⟨fun _ => 1,fun _ => 1,fun _ => 1,fun _ => 1⟩
  trunk : ∀ i, i≤N → Poisson c s W.trunk (P i).trunk (P (i+1)).trunk (Q (i+1)).trunk
  bridge : ∀ i, i≤N → Poisson b s W.bridge (P i).bridge (P (i+1)).bridge (Q (i+1)).bridge
  back : ∀ i, i≤N → Poisson d s W.back (P i).back (P (i+1)).back (Q (i+1)).back
  side : ∀ i, i≤N → Poisson e s W.side (P i).side (P (i+1)).side (Q (i+1)).side
  flux : ∀ i, i≤N → Joined c b (P (i+1)) (Q (i+1))
  killed : ∀ i, i≤N → (P (i+1)).trunk 0=0

structure Closed (d e : R) (Q : Nat → Tree R) (N : Nat) : Prop where
  back : ∀ i, i≤N → (Q (i+1)).back d=0
  side : ∀ i, i≤N → (Q (i+1)).side e=0

theorem Current.positive (h : Current c b d e s W P Q N) (hc : CompleteUnit R)
    (hs : 0<s) (q : Closed d e Q N) : ∀ i, i≤N+1 → Each c b d e (P i) := by
  intro i
  induction i with
  | zero =>
    intro _
    rw [h.seed]
    exact ⟨fun _ _ => zero_le_one,fun _ _ => zero_le_one,fun _ _ => zero_le_one,fun _ _ => zero_le_one⟩
  | succ i ih =>
    intro k
    have j : i≤N := by omega
    obtain ⟨a,b',d',e'⟩ := ih (by omega)
    exact tree hc ⟨h.flux i j,by rw [h.killed i j]; exact le_refl _,
        fun _ => by rw [q.back i j]; exact le_refl _,fun _ => by rw [q.side i j]; exact le_refl _⟩
      ((h.trunk i j).base hs a) ((h.bridge i j).base hs b')
      ((h.back i j).base hs d') ((h.side i j).base hs e')

end Arbor
