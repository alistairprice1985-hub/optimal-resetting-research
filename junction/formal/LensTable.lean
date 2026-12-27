import LensSeries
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

structure Table (L : R) (α : R → Nat → R) : Prop where
  reg : ∀ i, Reg L (fun x => α x i)
  nn : ∀ x,Inside L x → ∀ i,0≤α x i
  major : ∃ p, Short.Taylor.Entire p ∧ ∀ x,Inside L x → ∀ i, α x i≤p i

theorem Table.entire (t : Table L α) (i : Inside L x) : Short.Taylor.Entire (α x) := by
  obtain ⟨p,q,b⟩ := t.major
  refine ⟨t.nn x i,?_⟩
  intro r j
  obtain ⟨B,l⟩ := q.bound r j
  exact ⟨B,fun n => le_trans (Count.sum_mono (fun k _ =>
    mul_le_mul_of_nonneg_right (b x i k) (High.pow_nn j k))) (l n)⟩

theorem multiple (a : Short.Taylor.Entire p) (b : 0≤B) :
    Short.Taylor.Entire (fun i => B*p i) := by
  refine ⟨fun i => mul_nonneg b (a.nn i),?_⟩
  intro r j
  obtain ⟨d,q⟩ := a.bound r j
  refine ⟨B*d,?_⟩
  intro n
  have := mul_le_mul_of_nonneg_left (q n) b
  rw [←Count.sum_scale] at this
  exact le_trans (Count.sum_mono (fun i _ => by unfold term;grind)) this

def weight (w : R → R) (α : R → Nat → R) (x : R) (i : Nat) := w x*α x i
noncomputable def integ (α : R → Nat → R) (x : R) (i : Nat) := I (fun x => α x i) x

theorem Table.weighted (t : Table L α) (b : Reg L w) (o : Nonneg L w) :
    Table L (weight w α) := by
  obtain ⟨p,q,y⟩ := t.major
  obtain ⟨K,k,d⟩ := b.bound
  exact ⟨fun i => b.mul (t.reg i),fun x h i => mul_nonneg (o x h) (t.nn x h i),
    _,multiple q (le_of_lt k),fun x h i => mulWeak (o x h) (t.nn x h i) (d x h).2 (y x h i)⟩

theorem intBox (hc : CompleteUnit R) (t : Reg L f) (i : Inside L x)
    (o : Nonneg L f) (u : ∀ t,Inside L t → f t≤B) (b : 0≤B) :
    0≤I f x ∧ I f x≤L*B := by
  have := (Pr.primitive t hc).increment (x:=0) (y:=B) hc (le_refl _) i.1 i.2
    (fun y l r => ⟨o y ⟨l,le_trans r i.2⟩,u y ⟨l,le_trans r i.2⟩⟩)
  have := t.zero hc (le_trans i.1 i.2)
  have := mul_le_mul_of_nonneg_right i.2 b
  grind

theorem Table.integrated (t : Table L α) (hc : CompleteUnit R) (l : 0≤L) :
    Table L (integ α) := by
  obtain ⟨p,q,y⟩ := t.major
  have u (x : R) (h : Inside L x) (i : Nat) := intBox hc (t.reg i) h
    (fun x h => t.nn x h i) (fun x h => y x h i) (q.nn i)
  exact ⟨fun i => ofBV ((t.reg i).map hc),fun x h i => (u x h i).1,
    _,multiple q l,fun x h i => (u x h i).2⟩

noncomputable def evaluate (hc : CompleteUnit R) (t : Table L α) (x : R) : Map R := by
  classical
  exact if i : Inside L x then Prism.extension hc (t.entire i) else fun _ => real 0

theorem evaluateGerm (hc : CompleteUnit R) (t : Table L α) (i : Inside L x) (z : C R) (n : Nat) :
    Germ n (evaluate hc t x) z := by
  unfold evaluate
  rw [dif_pos i]
  exact Prism.extensionGerm _ _ _ _

theorem evalSum (hc : CompleteUnit R) (t : Table L α) (i : Inside L x) (z : C R) :
    Summed (fun k => real (α x k)*pow z k) (evaluate hc t x z) := by
  unfold evaluate
  rw [dif_pos i]
  exact Prism.represents _ _ _

def parts (α : R → Nat → R) (z : C R) (n : Nat) (x : R) :=
  total (fun k => real (α x k)*pow z k) n

theorem evalApprox (hc : CompleteUnit R) (t : Table L α) (z : C R) :
    ∀ ε:R,0<ε → ∃ k,∀ n,k≤n → ∀ x,Inside L x →
      mag (evaluate hc t x z-parts α z n x)≤ε := by
  obtain ⟨p,q,b⟩ := t.major
  obtain ⟨B,i⟩ := q.bound _ (magNN z)
  apply allTails hc (fun _ y => evalSum hc t y z) _ (q.pos (magNN z)) i
  intro x y j
  rw [magMul,magReal (t.nn x y j),magPow]
  exact mul_le_mul_of_nonneg_right (b x y j) (High.pow_nn (magNN z) j)
#print axioms evalApprox
end Optical.Lens
