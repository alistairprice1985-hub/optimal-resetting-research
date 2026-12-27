import BridgeTaylor
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof
namespace Bridge
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

variable {u v' d' : C R} {f g : Map R}

theorem Deriv.germ (p : Deriv f u v') : Germ 4 f u := by
  obtain ⟨g,e,h,_⟩ := p
  exact ⟨g,e,h⟩

theorem Deriv.const (z : C R) : Deriv (fun _ => z) u (real 0) := by
  refine ⟨_,At.all ?_,Germ.const (real 0),rfl⟩
  intro z
  apply ext <;> simp <;> grind

theorem Deriv.id : Deriv (fun z => z) u (real 1) := by
  refine ⟨_,At.all ?_,Germ.const (real 1),rfl⟩
  intro z
  apply ext <;> simp <;> grind

theorem Deriv.mul (a : Deriv f u v') (b : Deriv g u d') :
    Deriv (fun z => f z*g z) u (f u*d'+v'*g u) := by
  have v := b.germ.down
  obtain ⟨F,e,h,rfl⟩ := a
  obtain ⟨G,p,q,rfl⟩ := b
  unfold StepAt at e p
  refine ⟨_,(e.and p).imp ?_,((Germ.const (f u)).mul q).add (h.mul v),rfl⟩
  intro z l
  dsimp only
  rw [l.1,l.2]
  apply ext <;> simp <;> grind

theorem Deriv.add (a : Deriv f u v') (b : Deriv g u d') :
    Deriv (fun z => f z+g z) u (v'+d') := by
  obtain ⟨F,e,h,rfl⟩ := a
  obtain ⟨G,p,q,rfl⟩ := b
  unfold StepAt at e p
  refine ⟨_,(e.and p).imp ?_,h.add q,rfl⟩
  intro z l
  dsimp only
  rw [l.1,l.2]
  apply ext <;> simp <;> grind

theorem Deriv.comp (a : Deriv f (g u) v') (b : Deriv g u d') :
    Deriv (fun z => f (g z)) u (d'*v') := by
  have v := b.germ.down
  obtain ⟨F,e,h,rfl⟩ := a
  obtain ⟨G,p,q,rfl⟩ := b
  unfold StepAt at e p
  refine ⟨_,((v.cont.here.pull e).and p).imp ?_,q.mul (h.comp v),rfl⟩
  intro z l
  dsimp only
  rw [l.1,l.2]
  apply ext <;> simp <;> grind

theorem Deriv.sqArg (a : Deriv f (u*u) v') :
    Deriv (fun z => f (z*z)) u ((real 2*u)*v') := by
  have e : u*real 1+real 1*u=real 2*u := by apply ext <;> simp <;> grind
  rw [← e]
  exact a.comp (g:=fun z => z*z) (Deriv.id.mul Deriv.id)

theorem sqnMul (u v : C R) : sqn (u*v)=sqn u*sqn v := by
  unfold sqn
  simp only [mulRe,mulIm]
  grind

theorem sqnReal (a : R) : sqn (real a)=a^2 := by unfold sqn; simp; grind

theorem sqnSq (f : Map R) (x y : R) : sqn (f ⟨x,y⟩)=sq f x y := rfl

#print axioms Deriv.sqArg

end Bridge
