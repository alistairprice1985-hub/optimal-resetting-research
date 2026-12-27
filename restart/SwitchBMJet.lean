import SwitchInverse
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered Critical
namespace Switch.BM
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {x y z a b c p q s t r h : R} {n k : Nat}
variable {f g u v : R → R}


open Classical in
noncomputable def der (f : R → R) : R → R :=
  if d : ∃ g, Diff f g then Classical.choose d else fun _ => 0

theorem derEq (d : Diff f g) : der f=g := by
  have h : ∃ u, Diff f u := ⟨_,d⟩
  rw [der,dif_pos h]
  exact funext (fun x => (Classical.choose_spec h).unique d x)

inductive Nice : (R → R) → Prop
| const (x : R) : Nice (fun _ => x)
| id : Nice (fun x => x)
| eig {f : R → R} (a : R) (e : Diff f (fun x => a*f x)) : Nice f
| add {f g : R → R} (a : Nice f) (b : Nice g) : Nice (fun x => f x+g x)
| sub {f g : R → R} (a : Nice f) (b : Nice g) : Nice (fun x => f x-g x)
| mul {f g : R → R} (a : Nice f) (b : Nice g) : Nice (fun x => f x*g x)

theorem Nice.jet (d : Nice f) : ∃ g, Diff f g ∧ Nice g := by
  induction d with
  | const x => exact ⟨_,Diff.const x,.const 0⟩
  | id => exact ⟨_,Diff.id,.const 1⟩
  | eig a e => exact ⟨_,e,(Nice.const a).mul (.eig a e)⟩
  | add _ _ h k =>
    obtain ⟨_,u,m⟩ := h; obtain ⟨_,v,n⟩ := k
    exact ⟨_,u.add v,m.add n⟩
  | sub _ _ h k =>
    obtain ⟨_,u,m⟩ := h; obtain ⟨_,v,n⟩ := k
    exact ⟨_,u.sub v,m.sub n⟩
  | mul a b h k =>
    obtain ⟨_,u,m⟩ := h; obtain ⟨_,v,n⟩ := k
    exact ⟨_,u.mul v,(m.mul b).add (a.mul n)⟩

theorem Nice.diff (d : Nice f) : Diff f (der f) := by
  obtain ⟨_,u,_⟩ := d.jet; rw [derEq u]; exact u

theorem Nice.d (d : Nice f) : Nice (der f) := by
  obtain ⟨_,u,v⟩ := d.jet; rw [derEq u]; exact v

theorem Nice.dAdd (a : Nice f) (b : Nice g) :
    der (fun x => f x+g x)=(fun x => der f x+der g x) := derEq (a.diff.add b.diff)

theorem Nice.dSub (a : Nice f) (b : Nice g) :
    der (fun x => f x-g x)=(fun x => der f x-der g x) := derEq (a.diff.sub b.diff)

theorem Nice.dMul (a : Nice f) (b : Nice g) :
    der (fun x => f x*g x)=(fun x => der f x*g x+f x*der g x) := derEq (a.diff.mul b.diff)

theorem Nice.dScale (a : Nice f) (c : R) :
    der (fun x => c*f x)=(fun x => c*der f x) := by
  rw [(Nice.const c).dMul a,derEq (Diff.const _)]
  funext; grind

noncomputable def wr (u f : R → R) (x : R) := u x*der f x-der u x*f x

theorem Nice.wrN (a : Nice u) (b : Nice f) : Nice (wr u f) :=
  (a.mul b.d).sub (a.d.mul b)

def Good (ws : List (R → R)) := ∀ w∈ws, Nice w ∧ ∀ x, 0<x → w x≠0

noncomputable def run : List (R → R) → (R → R) → (R → R)
| [], f => f
| u::ws, f => run ws (wr u f)

variable {ws : List (R → R)}

theorem Good.tail (h : Good (u::ws)) : Good ws := fun _ m => h _ (by simp [m])
theorem Good.head (h : Good (u::ws)) : Nice u := (h u (by simp)).1

theorem Good.preserves (h : Good ws) (a : Nice f) : Nice (run ws f) := by
  induction ws generalizing f with
  | nil => exact a
  | cons u ws ih => exact ih h.tail (h.head.wrN a)

theorem Good.zero (h : Good ws) : run ws (fun _ => 0)=(fun _ => 0) := by
  induction ws with
  | nil => rfl
  | cons u ws ih =>
    rw [run,show wr u (fun _ => 0)=(fun _ => 0) by
      funext x; rw [wr,derEq (Diff.const _)]; grind]
    exact ih h.tail

theorem Good.add (h : Good ws) (a : Nice f) (b : Nice g) :
    run ws (fun x => f x+g x)=(fun x => run ws f x+run ws g x) := by
  induction ws generalizing f g with
  | nil => rfl
  | cons u ws ih =>
    rw [run,show wr u (fun x => f x+g x)=(fun x => wr u f x+wr u g x) by
      funext x; unfold wr; rw [a.dAdd b]; grind]
    exact ih h.tail (h.head.wrN a) (h.head.wrN b)

theorem Good.sub (h : Good ws) (a : Nice f) (b : Nice g) :
    run ws (fun x => f x-g x)=(fun x => run ws f x-run ws g x) := by
  induction ws generalizing f g with
  | nil => rfl
  | cons u ws ih =>
    rw [run,show wr u (fun x => f x-g x)=(fun x => wr u f x-wr u g x) by
      funext x; unfold wr; rw [a.dSub b]; grind]
    exact ih h.tail (h.head.wrN a) (h.head.wrN b)

theorem Good.scale (h : Good ws) (a : Nice f) (c : R) :
    run ws (fun x => c*f x)=(fun x => c*run ws f x) := by
  induction ws generalizing f with
  | nil => rfl
  | cons u ws ih =>
    rw [run,show wr u (fun x => c*f x)=(fun x => c*wr u f x) by
      funext x; unfold wr; rw [a.dScale]; grind]
    exact ih h.tail (h.head.wrN a)

#print axioms Good.add
end Switch.BM
