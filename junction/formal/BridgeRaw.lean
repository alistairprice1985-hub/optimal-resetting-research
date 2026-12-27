import BridgeFamily
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof
namespace Bridge
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

variable [Euclidean R] {q : Model R} {m : Nat → R → R}
variable {M : R} {i j : Nat}

structure Raw (q : Model R) (r : R) (n : Nat) : Prop where
  p : Entire q.P.complex
  s : Entire q.S.complex
  v : Entire q.V.complex
  w : Entire q.W.complex
  left : ∃ T, Tails q.x r (n+3) T
  right : ∃ T, Tails q.y r (n+3) T

theorem Raw.slit (h : Raw q r n) : Family Slit (n+3) (mean q) := by
  obtain ⟨_,a⟩ := h.left
  obtain ⟨_,b⟩ := h.right
  exact ((h.p.family.add (h.s.family.mul a.regular)).add
    (h.v.family.mul b.regular)).add
      (h.w.family.mul ((Entire.id.family.mul a.regular).mul b.regular))

theorem lawAdd (a b c : C R) : a*(b+c) = a*b+a*c := by
  apply ext <;> simp <;> grind

theorem lawSingle (a b c d : C R) : a*b*(c*d)=c*((a*d)*b) := by
  apply ext <;> simp <;> grind

theorem lawPair (a b c d e f : C R) : a*b*(c*(d*e*f))=c*(d*(a*e)*(b*f)) := by
  apply ext <;> simp <;> grind

theorem lawSwap (a b : C R) : a*b=b*a := by
  apply ext <;> simp <;> grind

theorem pairClear (a b c d e f x y z : C R) :
    a*b*c+d*((a*x)*b)+e*((b*y)*a)+f*(z*(a*x)*(b*y)) =
      a*b*(c+d*x+e*y+f*(z*x*y)) := by
  rw [lawAdd,lawAdd,lawAdd,lawSingle a b d x,lawPair,show a*b*(e*y)=e*((b*y)*a) by
    rw [lawSwap a b,lawSingle]]

theorem Raw.lift (h : Raw q r n) (ht : 0 < t) (s : Cut q t i j) :
    ∃ J dJ, Lift q (Q q t i j) J dJ n t := by
  obtain ⟨_,a⟩ := h.left
  obtain ⟨_,b⟩ := h.right
  obtain ⟨g,u,v⟩ := a.lift ht s.left
  obtain ⟨f,w,z⟩ := b.lift ht s.right
  have X := clearEntire q.x (t^2) i
  have Y := clearEntire q.y (t^2) j
  have F := (((qEntire q t i j).family.mul h.p.family).add
    (h.s.family.mul (u.mul Y.family))).add (h.v.family.mul (w.mul X.family))
  obtain ⟨df,c⟩ := F.add (h.w.family.mul ((Entire.id.family.mul u).mul w))
  refine ⟨_,df,c,?_⟩
  intro x k
  dsimp only
  rw [v x k,z x k]
  exact pairClear _ _ _ _ _ _ _ _ _

#print axioms Raw.lift

end Bridge
