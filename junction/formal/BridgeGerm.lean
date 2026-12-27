import BridgeComplex
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof
namespace Bridge
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

variable {u : C R} {f g : Map R}

def StepAt (f g : Map R) (u : C R) :=
  At u (fun z => f z=f u+(z-u)*g z)

def Germ : Nat → Map R → C R → Prop
  | 0,f,u => At u (Smooth0 f)
  | n+1,f,u => ∃ g, StepAt f g u ∧ Germ n g u

theorem Germ.cont (h : Germ n f u) : At u (Smooth0 f) := by
  induction n generalizing f with
  | zero => exact h
  | succ n ih =>
    obtain ⟨g,e,v⟩ := h
    unfold StepAt at e
    apply (e.open.and (ih v)).imp
    intro z l
    exact ((Smooth0.const (f u)).add
      ((Smooth0.id.sub (Smooth0.const u)).mul l.2)).localEq
        (l.1.imp (fun _ eq => eq.symm))

theorem Germ.down (h : Germ (n+1) f u) : Germ n f u := by
  induction n generalizing f with
  | zero => exact h.cont
  | succ n ih =>
    obtain ⟨g,e,v⟩ := h
    exact ⟨g,e,ih v⟩

theorem Germ.cut (h : Germ n f u) (a : k ≤ n) : Germ k f u := by
  induction n with
  | zero => obtain rfl : k=0 := (by omega); exact h
  | succ n ih =>
    by_cases b : k=n+1
    · rw [b]; exact h
    exact ih h.down (by omega)

theorem Germ.const (c : C R) : Germ n (fun _ => c) u := by
  induction n generalizing c with
  | zero => exact At.all (fun _ => Smooth0.const _)
  | succ n ih =>
    refine ⟨_,At.all ?_,ih (real 0)⟩
    intro z
    apply ext <;> simp <;> grind

theorem Germ.id : Germ n (fun z => z) u := by
  cases n with
  | zero => exact At.all (fun _ => Smooth0.id)
  | succ n =>
    refine ⟨_,At.all ?_,Germ.const (real 1)⟩
    intro z
    apply ext <;> simp <;> grind

theorem Germ.add (a : Germ n f u) (b : Germ n g u) :
    Germ n (fun z => f z+g z) u := by
  induction n generalizing f g with
  | zero =>
    exact (a.cont.and b.cont).imp (fun _ e => e.1.add e.2)
  | succ n ih =>
    obtain ⟨F,e,h⟩ := a
    obtain ⟨G,p,q⟩ := b
    unfold StepAt at e p
    refine ⟨_,(e.and p).imp ?_,ih h q⟩
    intro z l
    dsimp only
    rw [l.1,l.2]
    apply ext <;> simp <;> grind

theorem Germ.mul (a : Germ n f u) (b : Germ n g u) :
    Germ n (fun z => f z*g z) u := by
  induction n generalizing f g with
  | zero =>
    exact (a.cont.and b.cont).imp (fun _ e => e.1.mul e.2)
  | succ n ih =>
    have v := b.down
    obtain ⟨F,e,h⟩ := a
    obtain ⟨G,p,q⟩ := b
    unfold StepAt at e p
    refine ⟨_,(e.and p).imp ?_,(ih (Germ.const (f u)) q).add (ih h v)⟩
    intro z l
    dsimp only
    rw [l.1,l.2]
    apply ext <;> simp <;> grind

theorem Germ.comp (a : Germ n f (g u)) (b : Germ n g u) :
    Germ n (fun z => f (g z)) u := by
  induction n generalizing f g with
  | zero =>
    exact ((b.cont.here.pull a.cont).and b.cont).imp (fun _ e => e.1.comp e.2)
  | succ n ih =>
    have v := b.down
    obtain ⟨F,e,h⟩ := a
    obtain ⟨G,p,q⟩ := b
    unfold StepAt at e p
    refine ⟨_,((v.cont.here.pull e).and p).imp ?_,q.mul (ih h v)⟩
    intro z l
    dsimp only
    rw [l.1,l.2]
    apply ext <;> simp <;> grind

#print axioms Germ.comp

end Bridge
