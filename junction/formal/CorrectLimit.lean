import InverseArmCoercive
import InverseArmEndpoint
import DiskInv
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
def Late (P : Nat → Prop) := ∃ k, ∀ i, k ≤ i → P i
namespace Late
variable {P Q : Nat → Prop}
theorem all (u : ∀ i, P i) : Late P := ⟨0,fun i _ => u i⟩
theorem and (p : Late P) (q : Late Q) : Late (fun i => P i ∧ Q i) := by
  obtain ⟨a,h⟩ := p
  obtain ⟨b,k⟩ := q
  exact ⟨a+b,fun i e => ⟨h i (by omega),k i (by omega)⟩⟩
theorem imp (p : Late P) (q : ∀ i, P i → Q i) : Late Q := by
  obtain ⟨a,h⟩ := p
  exact ⟨a,fun i e => q i (h i e)⟩
theorem one (p : Late P) : ∃ i, P i := by
  obtain ⟨a,h⟩ := p
  exact ⟨a,h a (Nat.le_refl _)⟩
end Late

def Lim (f : Nat → R) (x : R) := ∀ d, 0 < d → Late (fun i => DiskProof.Close x d (f i))
namespace Lim
variable {f g : Nat → R} {x y : R}
theorem const (x : R) : Lim (fun _ => x) x :=
  fun _ p => Late.all (fun _ => DiskProof.center p _)
theorem apply (h : Lim f x) (k : Lim g y) {u : DiskProof.Plane R} (p : DiskProof.Cont u x y) :
    Lim (fun i => u (f i) (g i)) (u x y) := by
  intro d hd
  obtain ⟨δ,hδ,e⟩ := p d hd
  exact ((h δ hδ).and (k δ hδ)).imp (fun _ q => e _ _ q.1 q.2)
theorem mul (h : Lim f x) (k : Lim g y) : Lim (fun i => f i*g i) (x*y) :=
  h.apply k (DiskProof.Cont.real.mul DiskProof.Cont.imag)
theorem add (h : Lim f x) (k : Lim g y) : Lim (fun i => f i+g i) (x+y) :=
  h.apply k (DiskProof.Cont.real.add DiskProof.Cont.imag)
theorem sub (h : Lim f x) (k : Lim g y) : Lim (fun i => f i-g i) (x-y) :=
  h.apply k (DiskProof.Cont.real.sub DiskProof.Cont.imag)
theorem sq (h : Lim f x) : Lim (fun i => (f i)^2) (x^2) :=
  h.apply h DiskProof.Cont.real.sq
theorem cube (h : Lim f x) : Lim (fun i => (f i)^3) (x^3) := by
  simpa only [show ∀ x : R, x^2*x=x^3 by intro; grind] using h.sq.mul h
theorem up (h : Lim f x) (e : x<y) : Late (fun i => f i < y) :=
  (h _ (show 0 < y-x by grind)).imp (fun _ j => by unfold DiskProof.Close at j; grind)
theorem low (h : Lim f x) (e : y<x) : Late (fun i => y < f i) :=
  (h _ (show 0 < x-y by grind)).imp (fun _ j => by unfold DiskProof.Close at j; grind)
theorem le (h : Lim f x) (k : Lim g y) (v : Late (fun i => f i ≤ g i)) : x ≤ y := by
  by_cases z : x ≤ y
  · assumption
  obtain ⟨d,p,l,_⟩ := smaller (show 0 < x-y by grind) (show 0 < x-y by grind)
  obtain ⟨i,a,b,c⟩ := ((h.low (show y+d<x by grind)).and
    ((k.up (show y<y+d by grind)).and v)).one
  grind
theorem nn (h : Lim f x) (p : ∀ i, 0 ≤ f i) : 0 ≤ x :=
  (const 0).le h (Late.all p)
theorem congr (h : Lim f x) (p : ∀ i, f i=g i) (q : x=y) : Lim g y := by
  rw [←funext p,←q]; assumption
end Lim
#print axioms Lim.le
end Correct
