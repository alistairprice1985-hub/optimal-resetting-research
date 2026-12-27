import StoppedLimit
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

theorem compact (hc : CompleteUnit R) (U : Ultra R) (p : 0<B)
    (q : U.ev (fun i => -B≤f i ∧ f i≤B)) : ∃ a,Lim U f a := by
  let S := fun x : R => 0≤x ∧ U.ev (fun i => x≤f i+B)
  have z : S 0:=⟨le_refl _,expand q (by intro h y;grind)⟩
  have bound (x) (u : S x) : Coexist.Inside (2*B) x := by
    obtain ⟨i,a,b⟩:=often (both q u.2)
    exact ⟨u.1,by grind⟩
  obtain ⟨s,j,k,w⟩:=Coexist.sup hc (show 0<2*B by grind) S z bound
  refine ⟨s-B,?_⟩
  intro d i
  obtain ⟨x,h,b⟩:=w _ i
  rcases U.decide (fun z => s+d≤f z+B) with m|m
  · have :=k (s+d) ⟨by have :=j.1;grind,m⟩
    grind
  exact expand (both h.2 m) (by intro v e;unfold Close;grind)

noncomputable def value (U : Ultra R) (f : R → R) : R := by
  classical
  exact if a : ∃ x,Lim U f x then Classical.choose a else 0

theorem toValue (hc : CompleteUnit R) (U : Ultra R) (p : 0<B)
    (q : U.ev (fun i => -B≤f i ∧ f i≤B)) : Lim U f (value U f) := by
  have a:=compact hc U p q
  unfold value
  rw [dif_pos a]
  exact Classical.choose_spec a

theorem Lim.value_eq (p : Lim U f x) : value U f=x := by
  have a : ∃ y,Lim U f y:=⟨_,p⟩
  unfold value
  rw [dif_pos a]
  exact Lim.equal (Classical.choose_spec a) p (always U (fun _ => rfl))
#print axioms toValue

end Stopped
