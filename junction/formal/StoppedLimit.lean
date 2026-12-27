import StoppedFilter
import DiskCont
import CoexistTransition
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace Stopped
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e r s t u v x y z h l B C D X Y K L M : R} {i j k n m : Nat}
variable {f g F G S : R → R}

open DiskProof
variable {U : Ultra R} {P Q : R → Prop}

theorem both (p : U.ev P) (q : U.ev Q) : U.ev (fun h => P h ∧ Q h) :=
  U.ok.pair P Q p q
theorem expand (p : U.ev P) (q : ∀ h,P h → Q h) : U.ev Q := U.ok.enlarge P Q p q
theorem often (p : U.ev P) : ∃ h,P h := U.ok.exists_one P p
theorem always (U : Ultra R) (p : ∀ h,P h) : U.ev P :=
  U.small P ⟨1,zero_lt_one,fun h _ _ => p h⟩

def Lim (U : Ultra R) (f : R → R) (x : R) :=
  ∀ d,0<d → U.ev (fun h => Close x d (f h))

theorem Lim.const (U : Ultra R) (x : R) : Lim U (fun _ => x) x :=
  fun _ i => always U (fun _ => center i _)

theorem Lim.tiny (U : Ultra R) : Lim U (fun h => h) 0 := by
  intro e he
  obtain ⟨d,i,j,_⟩:=smaller he he
  exact U.small _ ⟨d,i,by intro h hp k;unfold Close;grind⟩

theorem Lim.apply (h : Lim U f x) (k : Lim U g y) {V : Plane R} (p : Cont V x y) :
    Lim U (fun i => V (f i) (g i)) (V x y) := by
  intro d hd
  obtain ⟨δ,hδ,e⟩ := p d hd
  exact expand (both (h δ hδ) (k δ hδ)) (fun _ q => e _ _ q.1 q.2)
theorem Lim.mul (h : Lim U f x) (k : Lim U g y) : Lim U (fun i => f i*g i) (x*y) :=
  h.apply k (Cont.real.mul Cont.imag)
theorem Lim.add (h : Lim U f x) (k : Lim U g y) : Lim U (fun i => f i+g i) (x+y) :=
  h.apply k (Cont.real.add Cont.imag)
theorem Lim.sub (h : Lim U f x) (k : Lim U g y) : Lim U (fun i => f i-g i) (x-y) :=
  h.apply k (Cont.real.sub Cont.imag)
theorem Lim.le (h : Lim U f x) (k : Lim U g y) (v : U.ev (fun i => f i ≤ g i)) : x ≤ y := by
  apply Classical.byContradiction
  intro q
  have ep : 0<(x-y)/3:=by grind
  obtain ⟨i,a,b,c⟩:=often (both (h _ ep) (both (k _ ep) v))
  unfold Close at a b;grind
theorem Lim.equal (h : Lim U f x) (k : Lim U g y) (v : U.ev (fun i => f i = g i)) : x=y :=
  le_antisymm (h.le k (expand v (fun _ p => by rw [p];exact le_refl _)))
    (k.le h (expand v (fun _ p => by rw [p];exact le_refl _)))
theorem Lim.congr (h : Lim U f x) (v : U.ev (fun i => f i = g i)) : Lim U g x := by
  intro e ep
  exact expand (both (h _ ep) v) (fun _ a => by rw [←a.2];exact a.1)
#print axioms Lim.le

end Stopped
