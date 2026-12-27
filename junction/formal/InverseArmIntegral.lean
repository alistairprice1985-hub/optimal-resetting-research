import InverseArmTouch
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper Short
namespace InverseArm
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {n K r s a b t z x u v w I L : R} {f g q : R → R} {Z : R → Jet R}

/- Tent of half width z and height z in the mass coordinate. -/
open Classical in
noncomputable def tent (z x : R) := if x ≤ z then x else if x ≤ 2*z then 2*z-x else 0

def Within (n x : R) := 0 ≤ x ∧ x ≤ n

/-- Integration on subintervals of [0,n]. One can take ok to mean piecewise continuous. -/
structure Integral (R : Type) [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] (n : R) where
  ok : (R → R) → Prop
  A : R → R → (R → R) → R
  constant : ∀ c, ok (fun _ => c)
  line : ok (fun x => x)
  hat : ∀ z, 0 < z → 2*z ≤ n → ok (tent z)
  add : ∀ f g, ok f → ok g → ok (fun x => f x+g x)
  mul : ∀ f g, ok f → ok g → ok (fun x => f x*g x)
  mono : ∀ a b f g, 0 ≤ a → a ≤ b → b ≤ n → ok f → ok g →
      (∀ x, a ≤ x → x ≤ b → f x ≤ g x) → A a b f ≤ A a b g
  piece : ∀ a b c f, 0 ≤ a → a ≤ b → b ≤ c → c ≤ n → ok f →
      A a c f = A a b f+A b c f
  unit : ∀ a b c, 0 ≤ a → a ≤ b → b ≤ n → A a b (fun _ => c)=(b-a)*c
  linear : ∀ a b, 0 ≤ a → a ≤ b → b ≤ n → 2*A a b (fun x => x)=b^2-a^2
  sum : ∀ a b f g, 0 ≤ a → a ≤ b → b ≤ n → ok f → ok g →
      A a b (fun x => f x+g x)=A a b f+A a b g
  scale : ∀ a b c f, 0 ≤ a → a ≤ b → b ≤ n → ok f →
      A a b (fun x => c*f x)=c*A a b f

namespace Integral
variable (l : Integral R n)

theorem nonneg (u : l.ok f) (i : 0 ≤ a) (j : a ≤ b) (k : b ≤ n)
    (p : ∀ x, a ≤ x → x ≤ b → 0 ≤ f x) : 0 ≤ l.A a b f := by
  have h := l.mono a b _ _ i j k (l.constant 0) u p
  rw [l.unit a b 0 i j k] at h; grind

theorem subOk (u : l.ok f) (v : l.ok g) : l.ok (fun t => f t-g t) := by
  rw [show (fun t => f t-g t)=(fun t => f t+(-1)*g t) by funext; grind]
  exact l.add _ _ u (l.mul _ _ (l.constant _) v)

theorem minus (u : l.ok f) (v : l.ok g) (i : 0 ≤ a) (j : a ≤ b) (k : b ≤ n) :
    l.A a b (fun x => f x-g x)=l.A a b f-l.A a b g := by
  rw [show (fun t => f t-g t)=(fun t => f t+(-1)*g t) by funext; grind]
  rw [l.sum _ _ _ _ i j k u (l.mul _ _ (l.constant _) v),l.scale _ _ _ _ i j k v]
  grind

theorem eq (u : l.ok f) (v : l.ok g) (i : 0 ≤ a) (j : a ≤ b) (k : b ≤ n)
    (p : ∀ x, a ≤ x → x ≤ b → f x = g x) : l.A a b f=l.A a b g :=
  le_antisymm (l.mono _ _ _ _ i j k u v (by intro x a b; have := p x a b; grind))
    (l.mono _ _ _ _ i j k v u (by intro x a b; have := p x a b; grind))

theorem cauchy (u : l.ok f) (f2 : l.ok (fun x => f x*f x))
    (i : 0 < b) (j : b ≤ n) :
    (l.A 0 b f)^2 ≤ b*l.A 0 b (fun x => f x*f x) := by
  let a := l.A 0 b f
  let h := fun x => b*f x-a
  have v := l.subOk (l.mul _ _ (l.constant b) u) (l.constant a)
  have w := l.nonneg (l.mul _ _ v v) (le_refl _) (le_of_lt i) j
    (fun x _ _ => by have := sq_nonneg (a:=h x); unfold h at *; grind)
  have t : (fun x => (b*f x-a)*(b*f x-a)) =
      (fun x => (b*b)*(f x*f x)+((-2*b*a)*f x+a*a)) := by funext; grind
  have k := le_of_lt i
  rw [t,l.sum _ _ _ _ (le_refl _) k j (l.mul _ _ (l.constant _) f2)
    (l.add _ _ (l.mul _ _ (l.constant _) u) (l.constant _)),
    l.sum _ _ _ _ (le_refl _) k j (l.mul _ _ (l.constant _) u) (l.constant _),
    l.scale _ _ _ _ (le_refl _) k j f2,l.scale _ _ _ _ (le_refl _) k j u,
    l.unit _ _ _ (le_refl _) k j] at w
  unfold a at w
  apply (mul_le_mul_iff_of_pos_left i).mp; grind

theorem area (zp : 0 < z) (sn : 2*z ≤ n) : l.A 0 n (tent z) = z^2 := by
  have h := l.hat z zp sn
  have lower : 0 ≤ z := le_of_lt zp
  have upper : z ≤ 2*z := by grind
  have zn : z ≤ n := by grind
  have z2 : 0 ≤ 2*z := by grind
  have l1 := l.linear 0 z (le_refl _) lower zn
  have l2 := l.linear z (2*z) lower upper sn
  rw [l.piece 0 z n _ (le_refl _) lower zn (le_refl _) h,
    l.piece z (2*z) n _ lower upper sn (le_refl _) h,
    l.eq h l.line (le_refl _) lower zn (by intro x a b; rw [tent,if_pos b]),
    l.eq h (l.subOk (l.constant (2*z)) l.line) lower upper sn
      (by intro x a b; unfold tent; split <;> grind),
    l.eq h (l.constant 0) z2 sn (le_refl _)
      (by intro x a b; unfold tent; split <;> grind),
    l.minus (l.constant _) l.line lower upper sn,l.unit _ _ _ lower upper sn,
    l.unit _ _ _ z2 sn (le_refl _)]
  grind

end Integral
#print axioms Integral.cauchy
#print axioms Integral.area
end InverseArm
