import BridgeAnalytic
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

theorem sqnPositive (a : R) (p : a≠0) : 0 < a^2 := by
  by_cases e : 0 < a
  · exact square e
  have := square (show 0 < -a by grind)
  grind

theorem nonzero_sq (e : u ≠ v') : 0 < sqn (u-v') := by
  unfold sqn
  simp only [subRe,subIm]
  by_cases a : u.re=v'.re
  · have := sqnPositive (u.im-v'.im) (by intro h; exact e (ext a (by grind)))
    have := sq_nonneg (a:=u.re-v'.re)
    grind
  have := sqnPositive (u.re-v'.re) (by grind)
  have := sq_nonneg (a:=u.im-v'.im)
  grind

theorem cancelStep {a b c d : C R} (h : a+b*c=a+b*d) : b*(c-d)=real 0 := by
  have r := congrArg C.re h
  have s := congrArg C.im h
  clear h
  apply ext <;> simp at r s ⊢ <;> grind

theorem difference {u : C R} (e : -u.im+y≠0) : C.mk x y ≠ u := by
  intro h
  have v : y=u.im := congrArg C.im h
  grind

theorem zeroBad (h : 0 < sqn (real (0:R))) : False := by rw [sqnReal] at h; grind

theorem Deriv.unique [Euclidean R] (a : Deriv f u v') (b : Deriv g u d')
    (eq : At u (fun z => f z=g z)) : v'=d' := by
  obtain ⟨F,e,h,rfl⟩ := a
  obtain ⟨G,p,q,rfl⟩ := b
  unfold StepAt at e p
  by_cases a : F u=G u
  · exact a
  exfalso
  have l := (h.cont.here.sub q.cont.here).squared.lower (nonzero_sq a)
  obtain ⟨i,j,ne,⟨⟨l1,l2⟩,l3⟩,l4⟩ :=
    Near.avoid (Near.and ((e.and p).and eq) l) (-u.im)
  let z : C R := ⟨i,j⟩
  have pos := nonzero_sq (u:=z) (v':=u) (difference ne)
  have w : f u+(z-u)*F z=g u+(z-u)*G z := l1.symm.trans (l3.trans l2)
  rw [eq.here] at w
  change 0 < sqn (F z-G z) at l4
  have k := mul_pos pos l4
  rw [←sqnMul,cancelStep w] at k
  exact zeroBad k

#print axioms Deriv.unique

end Bridge
