import VolPrimitive
import VolKernel
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper
namespace Short.Vol
open Short.Taylor
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {L x t : R} {f g h u v w : R → R}

theorem compareD (hc : CompleteUnit R) (d : D f u) (e : D g v)
    (a : f 0 ≤ g 0) (s : Below L u v) : Below L f g := by
  intro x hx
  obtain ⟨F,G,p,k⟩ := d.sub e
  have b := p.decreases hc (show (0:R) < 0+1 by grind)
    (show 0+1 ≤ x+1 by have := hx.1; grind) (by
      intro y l r
      have t := (k (y-1) (by grind)).2
      rw [show y-1+1=y by grind] at t
      have := s (y-1) ⟨by grind,by have := hx.2; grind⟩
      grind)
  rw [(k 0 (le_refl _)).1,(k x hx.1).1] at b
  grind

theorem sameD (hc : CompleteUnit R) (d : D f u) (e : D g v)
    (a : f 0 = g 0) (s : ∀ y, Inside L y → u y=v y) (x : R) (hx : Inside L x) :
    f x=g x := by
  apply le_antisymm
  · exact compareD hc d e (by rw [a]; exact le_refl _) (L:=L)
      (fun y h => by rw [s y h]; exact le_refl _) x hx
  exact compareD hc e d (by rw [a]; exact le_refl _) (L:=L)
    (fun y h => by rw [s y h]; exact le_refl _) x hx

theorem scaled (t : R) (d : D f u) : D (scale t f) (scale t u) := by
  apply ((D.const t).mul d).eq
  intro x _
  unfold scale
  grind

theorem mdD (n : Nat) : D (mono n) (fun x : R => md x n) := by
  induction n with
  | zero =>
    have a : (mono 0 : R → R)=(fun _ => 1) := by
      funext x; unfold mono; rw [Semiring.pow_zero]
    rw [a]
    exact D.const 1
  | succ n ih =>
    have a : (mono (n+1) : R → R)=(fun x => mono n x*x) := by
      funext x; unfold mono; rw [Semiring.pow_succ]
    rw [a]
    apply (ih.mul D.id).eq
    intro r _
    unfold mono
    rw [md_succ]
    grind

theorem regularMono (n : Nat) : Regular (mono n : R → R) := ⟨_,mdD n⟩

noncomputable def integration (hc : CompleteUnit R) (L : R) : Op L where
  T := I
  good := Regular
  poly := regularMono
  maps := fun p => ⟨_,(ftc hc p).2⟩
  nn := by
    intro f p h
    obtain ⟨z,d⟩ := ftc hc p
    exact compareD hc (D.const 0) d (by rw [z]; exact le_refl _) h
  compare := by
    intro f g t p q h
    obtain ⟨i,d⟩ := ftc hc p
    obtain ⟨j,e⟩ := ftc hc q
    exact compareD hc d (scaled t e) (by unfold scale; rw [i,j]; grind) h
  linear := by
    intro f g h t p q r s
    obtain ⟨i,d⟩ := ftc hc p
    obtain ⟨j,e⟩ := ftc hc q
    obtain ⟨k,a⟩ := ftc hc r
    exact sameD hc d (e.add (scaled t a)) (by rw [i,j,k]; grind) s

theorem integralPower (hc : CompleteUnit R) (n : Nat) (x : R) (hx : Inside L x) :
    ((n+1:Nat):R)*I (mono n) x = mono (n+1) x := by
  obtain ⟨z,d⟩ := ftc hc (regularMono (R:=R) n)
  apply sameD hc (scaled ((n+1:Nat):R) d) (mdD (n+1)) _ _ x hx
  · unfold scale mono
    rw [Semiring.pow_succ]
    unfold mono at z
    rw [z]
    grind
  exact fun _ _ => rfl

structure Speed (L : R) (w : R → R) : Prop where
  regular : Regular w
  floor : ∀ x, Inside L x → 1 ≤ w x

noncomputable def kernel (hc : CompleteUnit R) (s : Speed L w) : Kernel L where
  I := integration hc L
  w := w
  speed := s.floor
  closed := by
    intro f p
    obtain ⟨g,d⟩ := s.regular
    change Regular f at p
    obtain ⟨v,e⟩ := p
    exact ⟨_,d.mul e⟩
  powers := integralPower hc

#print axioms kernel
end Short.Vol
