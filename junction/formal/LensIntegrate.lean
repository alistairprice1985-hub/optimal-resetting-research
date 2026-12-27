import LensTable
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge DiskProof Moments
open Short.RI Short.Vol Short.Taylor Optical Correct.Barrier
namespace Optical.Lens
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y γ : R} {n k j i m N : Nat}
  {p q : Nat → R} {f g w F G : R → R} {u v z U V W : C R}

variable {α β : R → Nat → R} {δ ε Δ τ A D K : R} {P Q Y₀ : R → C R} {Z : C R}

theorem partPr (hc : CompleteUnit R) (t : Table L α) (z : C R) (n : Nat) :
    Pr L (fun x => (parts (integ α) z n x).re) (fun x => (parts α z n x).re) ∧
    Pr L (fun x => (parts (integ α) z n x).im) (fun x => (parts α z n x).im) := by
  induction n with
  | zero => exact ⟨Pr.const hc 0,Pr.const hc 0⟩
  | succ n ih =>
    have a := Pr.primitive (t.reg n) hc
    have b := ih.1.plus (a.scale hc (pow z n).re) hc
    have c := ih.2.plus (a.scale hc (pow z n).im) hc
    simp only [parts,total,integ,addRe,addIm,mulRe,mulIm,realRe,realIm,Semiring.zero_mul,
      Semiring.add_zero,show ∀ x:R,x-0=x by intros;grind] at *
    simp only [CommSemiring.mul_comm (pow z n).re,CommSemiring.mul_comm (pow z n).im] at b c
    exact ⟨b,c⟩

theorem evalUniform (hc : CompleteUnit R) (t : Table L α) (z : C R) :
    Uniform L (fun n x => (parts α z n x).re) (fun x => (evaluate hc t x z).re) ∧
    Uniform L (fun n x => (parts α z n x).im) (fun x => (evaluate hc t x z).im) := by
  constructor <;> intro ε e <;> obtain ⟨n,b⟩ := evalApprox hc t z ε e <;> refine ⟨n,?_⟩ <;>
    intro k h x i <;> have := b k h x i <;> have y := coordinates (evaluate hc t x z-parts α z k x) <;>
    rw [subRe,subIm] at y <;> grind

theorem intCP (hc : CompleteUnit R) (t : Table L α) (l : 0≤L) (z : C R) :
    CP L (fun x => evaluate hc (t.integrated hc l) x z) (fun x => evaluate hc t x z) := by
  obtain ⟨p,q⟩ := evalUniform hc t z
  obtain ⟨i,j⟩ := evalUniform hc (t.integrated hc l) z
  exact ⟨_,_,p.primitive i (fun n => (partPr hc t z n).1) hc,
    q.primitive j (fun n => (partPr hc t z n).2) hc,fun _ _ _ => ⟨rfl,rfl⟩⟩

theorem evalWeight (hc : CompleteUnit R) (t : Table L α) (b : Reg L w) (o : Nonneg L w)
    (i : Inside L x) (z : C R) :
    evaluate hc (t.weighted b o) x z = real (w x)*evaluate hc t x z := by
  apply (evalSum hc (t.weighted b o) i z).unique
  apply ((evalSum hc t i z).left (real (w x))).eq
  intro j;unfold weight;apply Bridge.ext <;>simp <;>grind

theorem evalZero (hc : CompleteUnit R) (t : Table L α) (l : 0≤L) (z : C R) :
    evaluate hc (t.integrated hc l) 0 z = real 0 := by
  apply (evalSum hc (t.integrated hc l) ⟨le_refl _,l⟩ z).unique
  intro ε h
  refine ⟨0,?_⟩
  intro m _hm
  have a : total (fun k => real (integ α 0 k)*pow z k) m=real 0 := by
    clear _hm
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [total,ih,show integ α 0 m=0 from (t.reg m).zero hc l]
      apply Bridge.ext <;>simp <;>grind
  rw [a,magIdent]
  exact h
#print axioms intCP
end Optical.Lens
