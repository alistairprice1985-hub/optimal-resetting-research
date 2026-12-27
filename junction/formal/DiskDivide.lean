import DiskInv
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace DiskProof
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

variable {f : Plane R}

theorem LogJet.inv (h : LogJet f x y) (p : 0 < f x y) :
    LogJet (fun i j => (f i j)⁻¹) x y := by
  obtain ⟨a,b,c,d,⟨u,v⟩,e⟩ := h
  have t := u.inv (by rw [Semiring.add_zero]; exact p)
  have s := v.inv (by rw [Semiring.add_zero]; exact p)
  simp only [Semiring.add_zero] at t s
  refine ⟨_,_,_,_,⟨t,s⟩,?_⟩
  have g := Field.inv_mul_cancel (a:=f x y) (by grind)
  have z := congrArg (fun u => u*((f x y)⁻¹)^4) e
  dsimp only at z ⊢
  grind

theorem Regular.norm {U V : Plane R} (c : ∀ x y, rad Z x y ≤ r^2 → Cont U x y ∧ Cont V x y)
    (h : ∀ x y, rad Z x y < r^2 → Hol U V x y) : Regular Z r (norm U V) :=
  ⟨fun x y p => (c x y p).1.sq.add (c x y p).2.sq, fun x y p => (h x y p).jet⟩

theorem Regular.pow (e : Regular Z r f) (n : Nat) :
    Regular Z r (fun x y => (f x y)^n) := by
  induction n with
  | zero => simp only [Semiring.pow_zero]; exact Regular.const _
  | succ n ih => simp only [Semiring.pow_succ _ n]; exact ih.mul e

theorem Regular.inv (e : Regular Z r f) (p : ∀ x y, rad Z x y ≤ r^2 → 0 < f x y) :
    Regular Z r (fun x y => (f x y)⁻¹) :=
  ⟨fun _ _ h => (e.cont _ _ h).inv (p _ _ h),
   fun i j h => (e.jet _ _ h).inv (p i j (by grind))⟩

#print axioms LogJet.inv

end DiskProof
