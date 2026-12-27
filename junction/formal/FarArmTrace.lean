import FarArmFaces
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Moments
namespace FarArm
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e h i j k l p q r s t u v x y z A B C D H K L M N P Q T W X Y Z δ ε μ : R}
variable {i₀ j₀ n : Nat} {f g F G E U V W₀ w₀ w₁ w₂ : R → R}
open Stopped
variable {N₀ : Ultra R} {P₀ Q₀ : R→Prop} {p₀ z₀ d₀ e₀' x₀ y₀ : R→R}
variable {Y₀ : R→R→R}
theorem fullLim (e₀ : Switch.BM.Exponential E) (lp : Lim N₀ p₀ p)
    (lx : Lim N₀ x₀ x) (ly : Lim N₀ y₀ y) (lz : Lim N₀ z₀ z) :
    Lim N₀ (fun h=>full E (p₀ h) (x₀ h) (y₀ h) (z₀ h)) (full E p x y z) := by
  have l:=expLimit e₀ lz
  have m:=expLimit e₀ (lp.mul lz)
  have n:=expLimit e₀ (neg lz)
  have q:=expLimit e₀ (neg (lp.mul lz))
  have t:=Lim.const N₀ 3
  exact ((((t.mul l).sub m).add (ly.mul (l.add m))).add (lx.mul (n.add q))).add
    ((lx.mul ly).mul ((t.mul n).sub q))

theorem normalLim (lx : Lim N₀ x₀ x) (ly : Lim N₀ y₀ y) :
    Lim N₀ (fun h=>normal (x₀ h) (y₀ h)) (normal x y) :=
  ((Lim.const N₀ 2).mul ((Lim.const N₀ 1).add lx)).mul ((Lim.const N₀ 1).add ly)

structure Trace (E : R→R) (p ε μ a z y : R) : Prop where
  range : 0≤y ∧ y<1
  pos : 0<total E p ε μ a z
  eq : total E p ε μ a z*(1-y)=base E μ a z

theorem fromUnit (hc : CompleteUnit R) (e₀ : Switch.BM.Exponential E)
    (q : Face E N₀ d₀ e₀' p ε μ a) (lp : Lim N₀ p₀ p) (lz : Lim N₀ z₀ z)
    (i : 0<z) (v : N₀.ev (fun h=>UnitRelation E (p₀ h) (d₀ h) (e₀' h) (z₀ h) (y₀ h))) :
    ∃ y, Lim N₀ y₀ y ∧ Trace E p ε μ a z y := by
  obtain ⟨x,w,l,m,o,s⟩:=q.limit z i z₀ lz
  have u:=expand v (Q:=fun h=>0≤y₀ h ∧ y₀ h≤1) (fun _ a=>a.2)
  obtain ⟨y,r⟩:=Stopped.compact hc N₀ (f:=y₀) zero_lt_one
    (expand u (by intro _ _;grind))
  have j:=(Lim.const N₀ 0).le r (expand u (fun _ a=>a.1))
  have k:=r.le (Lim.const N₀ 1) (expand u (fun _ a=>a.2))
  have b₀:=((fullLim e₀ lp l m lz).mul ((Lim.const N₀ 1).sub r)).equal
    (normalLim l m) (expand v (fun _ a=>normalized e₀ a))
  rw [o,s] at b₀
  have b₁ : 0<base E μ a z:=by
    unfold base
    have :=e₀.pos (-μ*z)
    rcases q.shape.mode with a|⟨a,_⟩ <;> rw [a] <;> grind
  have b₂ : 0<total E p ε μ a z:=by
    apply Classical.byContradiction
    intro d
    have :=mul_nonneg (show 0≤-(total E p ε μ a z) by grind) (show 0≤1-y by grind)
    grind (ematch := 0)
  refine ⟨y,r,⟨j,?_⟩,b₂,b₀⟩
  by_cases w₀ : y=1
  · rw [show 1-y=0 by grind,Semiring.mul_zero] at b₀
    rw [←b₀] at b₁
    grind
  grind (ematch := 0)
#print axioms fromUnit
end FarArm

