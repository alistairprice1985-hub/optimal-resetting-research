import ArborFlow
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

variable {H G W : Tree R} {P Q : Nat → Tree R}

def pw (A s : R) (i : Nat) := A*(2*s)^i

theorem step (A s : R) (i : Nat) : pw A s (i+1)=2*s*pw A s i := by
  unfold pw
  rw [Semiring.pow_succ]
  grind

structure Profile (c b d e s A : R) (W H G : Tree R) : Prop where
  trunk : Trial c s W.trunk H.trunk G.trunk
  bridge : Trial b s W.bridge H.bridge G.bridge
  back : Trial d s W.back H.back G.back
  side : Trial e s W.side H.side G.side
  links : Joined c b H G
  target : H.trunk 0=0
  seed : Each c b d e (sub A ⟨fun _ => 1,fun _ => 1,fun _ => 1,fun _ => 1⟩ H)

theorem Current.transport (h : Current c b d e s W P Q N) (hc : CompleteUnit R)
    (hs : 0<s) (p : Profile c b d e s A W H G)
    (u : ∀ i, i≤N → End (pw A s (i+1)*(P (i+1)).back d-H.back d)
      (pw A s (i+1)*(Q (i+1)).back d-G.back d))
    (v : ∀ i, i≤N → End (pw A s (i+1)*(P (i+1)).side e-H.side e)
      (pw A s (i+1)*(Q (i+1)).side e-G.side e)) :
    ∀ i, i≤N+1 → Each c b d e (sub (pw A s i) (P i) H) := by
  intro i
  induction i with
  | zero =>
    intro _
    rw [h.seed,show pw A s 0=A by unfold pw; rw [Semiring.pow_zero,Semiring.mul_one]]
    exact p.seed
  | succ i ih =>
    intro k
    have j : i≤N := by omega
    obtain ⟨a,b',d',e'⟩ := ih (by omega)
    have ends : Ends c b d e (sub (pw A s (i+1)) (P (i+1)) H)
        (sub (pw A s (i+1)) (Q (i+1)) G) := by
      refine ⟨(h.flux i j).sub p.links _,?_,u i j,v i j⟩
      dsimp only [sub,minus]
      rw [h.killed i j,p.target]
      grind
    rw [step] at ends ⊢
    exact tree hc ends ((h.trunk i j).edge hc hs p.trunk a)
      ((h.bridge i j).edge hc hs p.bridge b') ((h.back i j).edge hc hs p.back d')
      ((h.side i j).edge hc hs p.side e')

#print axioms Current.transport

end Arbor
