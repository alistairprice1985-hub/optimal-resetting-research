import BridgeGerm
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

theorem Germ.tails (h : Germ n f u) :
    ∃ T : Nat → Map R, T 0 = f ∧ (∀ i, i < n → StepAt (T i) (T (i+1)) u) ∧
      (∀ i, i ≤ n → At u (Smooth0 (T i))) := by
  induction n generalizing f with
  | zero => exact ⟨fun _ => f,rfl,fun _ i => by omega, fun _ _ => h.cont⟩
  | succ n ih =>
    have c := h.cont
    obtain ⟨g,e,v⟩ := h
    obtain ⟨T,rfl,s,t⟩ := ih v
    let F : Nat → Map R := fun i => match i with | 0 => f | j+1 => T j
    refine ⟨F,rfl,?_,?_⟩
    · intro i hi
      cases i with
      | zero => exact e
      | succ i => exact s i (by omega)
    intro i hi
    cases i with
    | zero => exact c
    | succ i => exact t i (by omega)

theorem StepAt.coordinates {T : Nat → Map R} (h : StepAt (T n) (T (n+1)) u) :
    Near u.re u.im (Step (fun i => Re (T i)) (fun i => Im (T i)) u.re u.im n) := by
  apply Near.imp h
  intro i j e
  have h := congrArg C.re e
  have k := congrArg C.im e
  simp only [addRe,addIm,mulRe,mulIm,subRe,subIm] at h k
  cases u
  unfold Step Re Im
  dsimp only at *
  grind

theorem Germ.taylor (h : Germ (n+3) f u) : TaylorData (sq f) u.re u.im n := by
  obtain ⟨T,rfl,s,t⟩ := h.tails
  exact ⟨fun i => Re (T i),fun i => Im (T i),Near.all (fun _ _ => rfl),
    fun i hi => (s i hi).coordinates,fun i hi => t (i+3) (by omega)⟩

theorem Germ.hol (h : Germ 3 f u) : Hol (Re f) (Im f) u.re u.im := by
  obtain ⟨T,rfl,s,t⟩ := h.tails
  have w : Ladder (fun i => Re (T i)) (fun i => Im (T i)) u.re u.im 0 :=
    ⟨fun i hi => (s i hi).coordinates,t 3 (by omega),by intros; omega⟩
  exact w.hol

theorem Germ.shifted {z : C R} (h : Germ n f (u+z)) : Germ n (shift f u) z :=
  Germ.comp (g:=fun z => u+z) h ((Germ.const u).add Germ.id)

def Deriv (f : Map R) (u v : C R) :=
  ∃ g, StepAt f g u ∧ Germ 3 g u ∧ g u=v

theorem zeroAdd (u : C R) : u+real 0=u := by apply ext <;> simp <;> grind

theorem Deriv.chart {d : C R} (v : Deriv f u d)
    (l : ∀ i j, rad 0 i j ≤ r^2 → Germ 3 f (u+C.mk i j)) :
    ∃ P Q, Chart0 r (Re (shift f u)) (Im (shift f u)) P Q ∧
      norm P Q 0 0 = sqn d := by
  obtain ⟨g,e,h,rfl⟩ := v
  have a : Germ 3 (shift g u) (real 0) :=
    Germ.shifted (by rw [zeroAdd]; exact h)
  refine ⟨Re (shift g u),Im (shift g u),
    ⟨fun i j h => (l i j h).shifted.cont.here,fun i j h =>
      (l i j (by grind)).shifted.hol,a.hol,a.cont.here,?_⟩,?_⟩
  · have c : Smooth0 (fun z => u+z) (real 0) := (Smooth0.const u).add Smooth0.id
    unfold StepAt at e
    rw [← zeroAdd u] at e
    have k := c.pull (P:=fun z => f z=f (u+real 0)+(z-(u+real 0))*g z) e
    apply Near.imp k
    intro i j t
    change f (u+C.mk i j)=_ at t
    unfold Re Im shift
    rw [t]
    simp only [addRe,addIm,mulRe,mulIm,subRe,subIm,realRe,realIm]
    unfold real
    grind
  change sqn (g (u+real 0))=_
  rw [zeroAdd]

#print axioms Deriv.chart

end Bridge
