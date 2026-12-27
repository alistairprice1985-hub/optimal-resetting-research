import SwitchBMKernel
import SwitchBMSides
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


def Valid (μ : List (R × R)) := ∀ i∈μ, 0<i.1 ∧ 0<i.2
def mix (μ : List (R × R)) (f : R → R) := total μ (fun i => i.2*f i.1)
structure Law (μ : List (R × R)) : Prop where
  valid : Valid μ
  norm : mix μ (fun _ => 1)=1
  ordered : μ.Pairwise (fun i j => i.1<j.1)

theorem Law.ne (m : Law μ) : μ≠[] := by
  intro h; have := m.norm; rw [h] at this; change (0:R)=1 at this; grind

theorem Valid.tail {i : R×R} (h : Valid (i::μ)) : Valid μ := fun _ m => h _ (by simp [m])
theorem Valid.head {i : R×R} (h : Valid (i::μ)) : 0<i.1 ∧ 0<i.2 := h i (by simp)

theorem mixCons (i : R × R) (μ : List (R × R)) (f : R → R) :
    mix (i::μ) f=i.2*f i.1+mix μ f := rfl

theorem mixZero (μ : List (R×R)) : mix μ (fun _ => 0)=0 :=
  vanish _ _ (by intros; grind)

theorem mixAdd (μ : List (R×R)) (f g : R → R) :
    mix μ (fun x => f x+g x)=mix μ f+mix μ g := by
  unfold mix; rw [←plus]; apply congrTotal; intros; grind

theorem mixScale (μ : List (R×R)) (a : R) (f : R → R) :
    mix μ (fun x => a*f x)=a*mix μ f := by
  unfold mix; rw [←FirstStep.scale]; apply congrTotal; intros; grind

theorem mixSub (μ : List (R×R)) (f g : R → R) :
    mix μ (fun x => f x-g x)=mix μ f-mix μ g := by
  rw [show (fun x => f x-g x)=(fun x => f x+ -1*g x) by funext; grind,mixAdd,mixScale]; grind

theorem mixEq (h : ∀ i∈μ, f i.1=g i.1) : mix μ f=mix μ g := by
  apply congrTotal; intro i m; rw [h _ m]

theorem mixNN (h : Valid μ) (l : ∀ x, 0<x → 0≤f x) : 0≤mix μ f := by
  induction μ with
  | nil => exact le_refl _
  | cons i μ ih =>
    rw [mixCons]
    have := mul_nonneg (le_of_lt h.head.2) (l _ h.head.1)
    have := ih h.tail; grind

theorem Law.positive (m : Law μ) (l : ∀ x, 0<x → 0<f x) : 0<mix μ f := by
  cases μ with
  | nil => exact False.elim (m.ne rfl)
  | cons i μ =>
    rw [mixCons]
    have := mul_pos m.valid.head.2 (l _ m.valid.head.1)
    have := mixNN (f:=f) m.valid.tail (fun x h => le_of_lt (l x h)); grind

theorem mixNice (m : Valid μ) (h : ∀ a, 0<a → Nice (F a)) :
    Nice (fun s => mix μ (fun a => F a s)) := by
  induction μ with
  | nil => exact .const 0
  | cons i μ ih => exact ((Nice.const i.2).mul (h _ m.head.1)).add (ih m.tail)

theorem mixOp (m : Valid μ) (h : ∀ a, 0<a → Nice (F a)) (z : Good ws) :
    run ws (fun s => mix μ (fun a => F a s))=(fun s => mix μ (fun a => run ws (F a) s)) := by
  induction μ with
  | nil => exact z.zero
  | cons i μ ih =>
    simp only [mixCons]
    rw [z.add ((Nice.const i.2).mul (h _ m.head.1)) (mixNice m.tail h),
       z.scale (h _ m.head.1),ih m.tail]

theorem mixSlope (m : Valid μ) (h : ∀ a, 0<a → LocalDer (F a) (fun x => G a x*f x)) :
    LocalDer (fun x => mix μ (fun a => F a x)) (fun x => mix μ (fun a => G a x)*f x) := by
  induction μ with
  | nil =>
    apply (LocalDer.ofNice (Nice.const (0:R))).same
    intro x; rw [derEq (Diff.const _)]; simp only [mix,total]; grind
  | cons i μ ih =>
    apply (((h _ m.head.1).scale i.2).add (ih m.tail)).same
    intro x; rw [mixCons]; grind

def transformF (E : R → R) (μ : List (R × R)) (s : R) := mix μ (fun x => heat E x s)
def topF (E : R → R) (μ : List (R × R)) (s : R) := mix μ (fun x => x*atom E x s)
def bottomF (E : R → R) (μ : List (R × R)) (s : R) := 2*(1-transformF E μ s)*(1-transformF E μ s)

#print axioms mixOp
end Switch.BM
