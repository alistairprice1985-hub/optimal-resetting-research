import BridgeWronskian
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof
namespace Bridge
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

variable [Euclidean R] {Ω : C R → Prop} {f g : Map R} {u : Arm R} {q : Model R}

def Family (Ω : C R → Prop) (n : Nat) (f : Map R) :=
  ∃ df, ∀ z, Ω z → Analytic n f df z

theorem Family.add (a : Family Ω n f) (b : Family Ω n g) :
    Family Ω n (fun z => f z+g z) := by
  obtain ⟨_,h⟩ := a
  obtain ⟨_,l⟩ := b
  exact ⟨_,fun z p => (h z p).add (l z p)⟩

theorem Family.mul (a : Family Ω n f) (b : Family Ω n g) :
    Family Ω n (fun z => f z*g z) := by
  obtain ⟨_,h⟩ := a
  obtain ⟨_,l⟩ := b
  exact ⟨_,fun z p => (h z p).mul (l z p)⟩

theorem Entire.family (h : Entire f) : Family Ω n f := by
  obtain ⟨_,h⟩ := h
  exact ⟨_,fun z _ => h _ _⟩

def round (t : R) (z : C R) := mag z < 90*t^2

structure Tails (u : Arm R) (r : R) (n : Nat) (T : Nat → Map R) : Prop where
  whole : T 0=u.response
  regular : Family Slit n u.response
  recurrence : ∀ i z, Slit z →
    (real (u.μ i)+z)*(T i z-T (i+1) z) = real ((u.μ i+r)*u.mass i)
  tail : ∀ i t, 0 < t → (∀ j, i ≤ j → 100*t^2 < u.μ j) → Family (round t) n (T i)

def PolyPart (u : Arm R) (r d : R) : Nat → Map R
  | 0 => fun _ => real 0
  | i+1 => fun z => PolyPart u r d i z*single u d z i +
      clear u d i z*(real ((u.μ i+r)*u.mass i)*real ((u.μ i+d)⁻¹))

theorem polyEntire (u : Arm R) (r d : R) (i : Nat) : Entire (PolyPart u r d i) := by
  induction i with
  | zero => exact Entire.const (real 0)
  | succ i ih =>
    exact (ih.mul (((Entire.const _).add Entire.id).mul (Entire.const _))).add
      ((clearEntire u d i).mul (Entire.const _))

theorem clearAlg (a b c d e f g h : C R) (x : b*c=a+b*d)
    (y : e*(d-f)=g) :
    (b*(e*h))*c=a*(e*h)+b*(g*h)+(b*(e*h))*f := by
  rw [← y]
  have z : (b*(e*h))*c=(b*c)*(e*h) := by apply ext <;> simp <;> grind
  rw [z,x]
  apply ext <;> simp <;> grind

variable {T : Nat → Map R}

theorem Tails.identity (h : Tails u r n T) (d : R) (z : C R) (w : Slit z)
    (i : Nat) : clear u d i z*u.response z=PolyPart u r d i z+clear u d i z*T i z := by
  induction i with
  | zero =>
    rw [h.whole]
    change _=real 0+_
    apply ext <;> simp <;> grind
  | succ i ih =>
    exact clearAlg _ _ _ _ _ _ _ _ ih (h.recurrence i z w)

theorem Tails.lift (h : Tails u r n T) (ht : 0 < t)
    (s : ∀ j, k ≤ j → 100*t^2 < u.μ j) :
    ∃ g, Family (round t) n g ∧ ∀ z, Slit z → g z=clear u (t^2) k z*u.response z :=
  ⟨_,(polyEntire u r (t^2) k).family.add
    ((clearEntire u (t^2) k).family.mul (h.tail k t ht s)),
    fun z w => (h.identity _ z w k).symm⟩

#print axioms Tails.lift

end Bridge
