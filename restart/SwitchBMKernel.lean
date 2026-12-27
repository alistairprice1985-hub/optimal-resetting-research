import SwitchBMPoly
import SwitchBMTransport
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


theorem transform (e : Exponential E) (h : Nice v) (p : Horner n F u) :
    ∃ G, Horner (n+1) G (fun s => -(v s*u s)) ∧
    ∀ x, wr v (fun s => F x s*heat E x s)=(fun s => G x s*heat E x s) := by
  have q := ((p.derivative.raise.sub p.shift).scale h).sub (p.raise.scale h.d)
  rw [show (fun s => v s*(0-u s)-der v s*0)=(fun s => -(v s*u s)) by funext; grind] at q
  refine ⟨_,q,?_⟩
  intro x; funext s
  have d : der (heat E x)=(fun s => -x*heat E x s) := derEq (e.linear _)
  rw [wr,(p.family.sec x).dMul ((Pair.heat e).sec x),d]
  unfold ds
  grind

theorem operator (e : Exponential E) (h : Good ws) (p : Horner n F u)
    (nz : ∀ s, 0<s → u s≠0) :
    ∃ G v, Horner (n+ws.length) G v ∧ (∀ s, 0<s → v s≠0) ∧
      ∀ x, run ws (fun s => F x s*heat E x s)=(fun s => G x s*heat E x s) := by
  induction ws generalizing F u n with
  | nil => exact ⟨_,_,p,nz,fun _ => rfl⟩
  | cons w ws ih =>
    obtain ⟨G,q,m⟩ := transform e h.head p
    have z (s : R) (l : 0<s) : -(w s*u s)≠0 := by
      have b := (h w (by simp)).2 s l
      have c := nz _ l
      have := congrArg (·*w s) (Field.inv_mul_cancel (a:=u s) c)
      intro eq
      have e1 : w s*u s=0 := by grind
      have := congrArg (·*(u s)⁻¹) e1
      grind
    obtain ⟨B,v,d,m0,t⟩ := ih h.tail q z
    rw [show n+(w::ws).length=n+1+ws.length by simp; omega]
    refine ⟨B,v,d,m0,?_⟩
    intro x; rw [run,m,t]

def atom (E : R → R) (x s : R) := (s*s*s)*heat E x s

theorem atomPair (e : Exponential E) : Pair (atom E) :=
  (Pair.row ((Nice.id.mul Nice.id).mul Nice.id)).mul (.heat e)

theorem limited (e : Exponential E) (h : Good ws) (l : 0<s) {xs : List R}
    (o : xs.Pairwise (· < ·)) (z : ∀ x∈xs, run ws (atom E x) s=0) :
    xs.length ≤ ws.length := by
  obtain ⟨F,v,p,q,m⟩ := operator e h (.nil ((Nice.id.mul Nice.id).mul Nice.id))
    (fun x l => by have := mul_pos (mul_pos l l) l; grind)
  rw [Nat.zero_add] at p
  apply p.roots (q s l) o
  intro x b
  have a := z x b
  unfold atom at a
  rw [m] at a
  apply Design.cancelR (e.pos (-x*s))
  unfold heat at a; grind

#print axioms limited
end Switch.BM
