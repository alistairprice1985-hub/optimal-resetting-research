import ArborNetwork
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

variable {W U V H : Tree R}

def dist (A : R) (F : R → R) := fun x => A-F x
def neg (F : R → R) := fun x => 0-F x

theorem Poisson.major (p : Poisson L s ρ u F f) (hc : CompleteUnit R)
    (hs : 0<s) (q : Nonneg L (dist (s*B) u)) : Edge L (dist B F) (neg f) := by
  have e := (Pr.const hc B).minus p.position hc
  have v := (Pr.const hc 0).minus p.slope hc
  refine ⟨p.length,e,_,s,v,hs,?_⟩
  intro x hx t
  have z := p.floor _ hx
  have a := mul_nonneg (show 0≤ρ x by grind) (q x hx)
  have b := mul_nonneg (mul_nonneg (le_of_lt hs) (show 0≤ρ x-1 by grind))
    (show 0≤ -dist B F x by grind)
  dsimp only [dist] at *
  grind

def cap (A : R) (U : Tree R) : Tree R :=
  ⟨dist A U.trunk,dist A U.bridge,dist A U.back,dist A U.side⟩

def BelowMax (c b d e A : R) (U : Tree R) := Each c b d e (cap A U)

theorem Equation.major (h : Equation c b d e s W U V H) (hc : CompleteUnit R)
    (hs : 0<s) (hb : 0≤B) (q : BelowMax c b d e (s*B) U) :
    BelowMax c b d e B V := by
  let J : Tree R := ⟨neg H.trunk,neg H.bridge,neg H.back,neg H.side⟩
  have e1 : Joined c b (cap B V) J := by
    obtain ⟨⟨_,_⟩,_,_,_⟩ := h.joined
    constructor <;> dsimp only [cap,J,dist,neg] <;> grind
  have e2 : Ends c b d e (cap B V) J := by
    obtain ⟨_,_⟩ := h.reflecting
    have := h.target
    refine ⟨e1,?_,fun _ => ?_,fun _ => ?_⟩ <;> dsimp only [cap,J,dist,neg] <;> grind
  exact tree hc e2 (h.trunk.major hc hs q.1) (h.bridge.major hc hs q.2.1)
    (h.back.major hc hs q.2.2.1) (h.side.major hc hs q.2.2.2)

#print axioms Equation.major

end Arbor
