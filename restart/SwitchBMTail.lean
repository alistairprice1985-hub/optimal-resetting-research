import SwitchBMLaw
import SwitchBMArea
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered Critical
namespace Switch.BM
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {x y z a b c p q s t r h : R} {n k : Nat}
variable {f g u v : R → R}
variable {E : R → R}
variable {F G : R → R → R} {ws : List (R → R)}
open FirstStep
variable {μ ν : List (R × R)}


noncomputable def tail (E : R → R) (μ : List (R×R)) (x s : R) :=
  mix μ (fun a => mix μ (fun b => layer E a b x s))

noncomputable def density (μ : List (R×R)) (x : R) :=
  mix μ (fun a => mix μ (fun b => area a b x))

theorem Law.densityPos (m : Law μ) (l : 0<x) : 0<density μ x :=
  m.positive (fun a v => m.positive (fun b h => areaPos v h l))

theorem tailNice (e : Exponential E) (m : Valid μ) (x : R) : Nice (tail E μ x) :=
  mixNice (F:=fun a s => mix μ (fun b => layer E a b x s)) m
    (fun a _ => mixNice (F:=fun b => layer E a b x) m (fun _ _ => layerNice e _ _ _))

theorem tailZero (e : Exponential E) (m : Law μ) : tail E μ 0=bottomF E μ := by
  funext s
  have i : mix μ (fun x => 1-heat E x s)=1-transformF E μ s := by
    rw [mixSub,m.norm]; rfl
  have h (a : R) (p : 0<a) :
      mix μ (fun b => layer E a b 0 s)=2*(1-transformF E μ s)*(1-heat E a s) := by
    have q : mix μ (fun b => layer E a b 0 s)=
        mix μ (fun b => 2*(1-heat E a s)*(1-heat E b s)) :=
      mixEq (fun j l => layerIdentity e p (m.valid _ l).1 s)
    rw [q,mixScale,i]; grind
  have j : tail E μ 0 s=mix μ (fun a => 2*(1-transformF E μ s)*(1-heat E a s)) :=
    mixEq (fun j l => h _ (m.valid _ l).1)
  rw [j,mixScale,i]; rfl

theorem tailOp (e : Exponential E) (m : Valid μ) (h : Good ws) (x s : R) :
    run ws (tail E μ x) s =
      mix μ (fun a => mix μ (fun b => run ws (layer E a b x) s)) := by
  let F := fun a s => mix μ (fun b => layer E a b x s)
  have n (a : R) (_ : 0<a) : Nice (F a) :=
    mixNice (F:=fun b => layer E a b x) m (fun _ _ => layerNice e _ _ _)
  change run ws (fun s => mix μ (fun a => F a s)) s=_
  rw [mixOp m n h]
  apply mixEq; intro i _
  unfold F
  rw [mixOp (F:=fun b => layer E i.1 b x) m (fun _ _ => layerNice e _ _ _) h]

theorem tailSlope (e : Exponential E) (m : Valid μ) (h : Good ws) (s : R) :
    LocalDer (fun x => run ws (tail E μ x) s)
      (fun x => density μ x * (-run ws (atom E x) s)) := by
  simp only [tailOp e m h]
  exact mixSlope (F:=fun a x => mix μ (fun b => run ws (layer E a b x) s))
    (G:=fun a x => mix μ (fun b => area a b x)) m
    (fun a _ => mixSlope (F:=fun b x => run ws (layer E a b x) s)
      (G:=fun b => area a b) m (fun b _ => layerSlope e h a b s))

#print axioms tailSlope
end Switch.BM
