import CauchyPositive
open Std Lean.Grind
namespace Cauchy
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
variable {F A : Type} [Field F]

/-- Algebraic certificate of rational differentiation away from the listed poles.
Only constants, reciprocal linear functions, sums and products are needed. -/
inductive Jet (nodes : List F) : (F → F) → (F → F) → Prop where
  | const (a : F) : Jet nodes (fun _ => a) (fun _ => 0)
  | pole (a : F) (h : a ∈ nodes) :
    Jet nodes (fun z => (z-a)⁻¹) (fun z => (z-a)⁻¹ * (a-z)⁻¹)
  | add {f g df dg} (p : Jet nodes f df) (q : Jet nodes g dg) :
    Jet nodes (fun z => f z + g z) (fun z => df z + dg z)
  | mul {f g df dg} (p : Jet nodes f df) (q : Jet nodes g dg) :
    Jet nodes (fun z => f z * g z) (fun z => df z * g z + f z * dg z)
  | eq {f df dg} (p : Jet nodes f df) (h : ∀ z, z ∉ nodes → df z = dg z) :
    Jet nodes f dg

def Exact (nodes : List F) (g : F → F) := ∃ f, Jet nodes f g

variable {nodes : List F} {f g : F → F}

theorem Exact.add (u : Exact nodes f) (v : Exact nodes g) :
    Exact nodes (fun z => f z + g z) := by
  obtain ⟨_,h⟩ := u
  obtain ⟨_,i⟩ := v
  exact ⟨_,h.add i⟩

theorem Exact.eq (u : Exact nodes f) (e : ∀ z, z ∉ nodes → f z = g z) :
    Exact nodes g := by
  obtain ⟨_,h⟩ := u
  exact ⟨_,h.eq e⟩

theorem Exact.scale (a : F) (u : Exact nodes f) :
    Exact nodes (fun z => a * f z) := by
  obtain ⟨_,h⟩ := u
  refine ⟨_, ((Jet.const a).mul h).eq ?_⟩
  intro z _
  grind

theorem Exact.pickSum (xs : List A) (u : A → List A → F → F)
    (h : ∀ a ys, xs.Perm (a::ys) → Exact nodes (u a ys)) :
    Exact nodes (fun z => pick xs (fun a ys => u a ys z)) := by
  induction xs generalizing u with
  | nil => exact ⟨_,.const 0⟩
  | cons x xs ih =>
    exact (h x xs (.refl _)).add (ih (fun a ys => u a (x::ys))
      (fun a ys p => h a _ ((p.cons x).trans (.swap _ _ _))))

def recip : List F → F → F
  | [], _ => 1
  | x::xs, z => (z-x)⁻¹ * recip xs z

theorem recip_perm {xs ys : List F} (p : xs.Perm ys) (z : F) : recip xs z = recip ys z := by
  induction p with
  | nil => rfl
  | cons a p ih => rw [recip,recip,ih]
  | swap a b xs => simp only [recip]; grind
  | trans _ _ i j => exact i.trans j

theorem recip_jet (xs : List F) (h : ∀ x ∈ xs, x ∈ nodes) :
    Jet nodes (recip xs) (fun z => recip xs z * pick xs (fun x _ => (x-z)⁻¹)) := by
  induction xs with
  | nil =>
    refine (Jet.const 1).eq ?_
    intro z _
    simp only [pick,recip]
    grind
  | cons x xs ih =>
    refine ((Jet.pole x (h x (by simp))).mul (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))).eq ?_
    intro z _
    rw [pick,recip]
    grind

def roots : List F → F → F
 | [], _ => 1
 | b::bs, z => (b+z) * roots bs z

def rows (bs : List F) (n : Nat) := bs.map some ++ List.replicate n none

/-- Signed kernel. The extra row has entries 1/(x-z). -/
def kernel (bs : List F) (n : Nat) (xs : List F) (z : F) :=
  roots bs z * recip xs z * minor (some (-z)::rows bs n) xs

theorem flat (rs : List (Option F)) (h : ∀ a ∈ rs, a = none)
    (xs ys : List F) (len : xs.length = ys.length) :
    minor rs xs = minor rs ys := by
  induction xs generalizing rs ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons => simp at len
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      simp only [minor,per]
      apply pick_congr
      intro a as p
      rw [h a (restrict p)]
      exact congrArg (entry none y * ·)
        (ih as (fun b hb => h b (rest p b hb)) ys (by simpa using len))

theorem base (n : Nat) (xs : List F) (h : ∀ x ∈ xs, x ∈ nodes) :
    Exact nodes (kernel [] n xs) := by
  let c := minor (rows ([]:List F) n) (xs.drop 1)
  apply Exact.eq (Exact.scale c (show Exact nodes _ from ⟨_,recip_jet xs h⟩))
  intro z _
  rw [kernel,roots,minor,expand_row]
  have e : pick xs (fun y ys => entry (some (-z)) y * per entry (rows [] n) ys) =
      c * pick xs (fun y _ => (y-z)⁻¹) := by
    rw [←pick_scale]
    apply pick_congr
    intro y ys p
    have l := p.length_eq
    have t : c = minor (rows [] n) ys := by
      apply flat
      · intro a ha
        simp [rows,List.mem_replicate] at ha
        grind
      · simp only [List.length_drop,List.length_cons] at l ⊢; omega
    rw [t,entry,show -z+y = y-z by grind,minor]
    grind
  rw [e]
  grind


theorem row_first (a : Option F) (rs : List (Option F)) (xs : List F) (z : F) :
    minor (some (-z)::a::rs) xs =
      pick xs (fun x ys => entry a x * minor (some (-z)::rs) ys) := by
  unfold minor
  rw [rows_perm entry (.swap a (some (-z)) rs),expand_row]

theorem move_none (bs : List F) (n : Nat) (xs : List F) (z : F) :
    minor (some (-z)::rows bs (n+1)) xs = minor (some (-z)::none::rows bs n) xs := by
  apply rows_perm
  apply List.Perm.cons
  unfold rows
  rw [List.replicate_succ]
  exact List.perm_middle

theorem factor {x z b : F} (h : b+x ≠ 0) (ne : z ≠ x) :
    (b+z) * (z-x)⁻¹ * (b+x)⁻¹ = (z-x)⁻¹ + (b+x)⁻¹ := by
  have i := congrArg (· * (z-x)⁻¹) (Field.mul_inv_cancel h)
  have j := congrArg (· * (b+x)⁻¹) (Field.mul_inv_cancel (show z-x ≠ 0 by grind))
  grind

/-- Remove one root by making its row constant or deleting the column
assigned to it. The identity involves no differences of distinct nodes. -/
theorem lower (b : F) (bs : List F) (n : Nat) (xs : List F) (z : F)
    (h : ∀ x ∈ xs, b+x ≠ 0) (ne : z ∉ xs) :
    kernel (b::bs) n xs z =
    kernel bs (n+1) xs z + pick xs (fun x ys => (b+x)⁻¹ * kernel bs n ys z) := by
  unfold kernel
  rw [roots,show rows (b::bs) n = some b::rows bs n by simp [rows],
    move_none,row_first,row_first,←pick_scale,←pick_scale,←pick_add]
  apply pick_congr
  intro x ys p
  rw [entry,entry,recip_perm p,recip]
  have v := factor (h x (restrict p)) (show z ≠ x by intro e; subst z; exact ne (restrict p))
  have := congrArg (· * (roots bs z * recip ys z * minor (some (-z)::rows bs n) ys)) v
  grind

theorem primitive (bs : List F) (n : Nat) (xs : List F)
    (h : ∀ b ∈ bs, ∀ x ∈ xs, b+x ≠ 0) (sub : ∀ x ∈ xs, x ∈ nodes) :
    Exact nodes (kernel bs n xs) := by
  induction bs generalizing n xs with
  | nil => exact base n xs sub
  | cons b bs ih =>
    have t : ∀ a ∈ bs, ∀ x ∈ xs, a+x ≠ 0 :=
      fun a ha => h a (List.mem_cons_of_mem b ha)
    have u := ih (n+1) xs t sub
    have v : Exact nodes (fun z => pick xs (fun x ys => (b+x)⁻¹ * kernel bs n ys z)) := by
      apply Exact.pickSum xs (fun x ys z => (b+x)⁻¹ * kernel bs n ys z)
      intro x ys p
      exact Exact.scale _ (ih n ys (fun a ha y hy => t a ha y (rest p y hy))
        (fun y hy => sub y (rest p y hy)))
    apply (u.add v).eq
    intro z hz
    exact (lower b bs n xs z (h b (by simp)) (fun e => hz (sub z e))).symm

/-- The paper's sign convention and arbitrary scalar normalization. -/
theorem repeated (bs : List F) (n : Nat) (xs : List F) (c : F)
    (h : ∀ b ∈ bs, ∀ x ∈ xs, b+x ≠ 0) :
    Exact xs (fun z => roots bs z * recip xs z *
      pick xs (fun x ys => (c * minor (rows bs n) ys) / (z-x))) := by
  apply (Exact.scale (-c) (primitive bs n xs h (fun _ e => e))).eq
  intro z hz
  have e : pick xs (fun x ys => (c * minor (rows bs n) ys) / (z-x)) =
      -c * minor (some (-z)::rows bs n) xs := by
    unfold minor
    rw [expand_row,←pick_scale]
    apply pick_congr
    intro x ys p
    rw [Field.div_eq_mul_inv,entry]
    have ne : z ≠ x := by intro e; subst z; exact hz (restrict p)
    have i := Field.mul_inv_cancel (show z-x ≠ 0 by grind)
    have j := Field.mul_inv_cancel (show -z+x ≠ 0 by grind)
    have aux : (z-x)⁻¹ = -(-z+x)⁻¹ := by
      have := congrArg (· * (-z+x)⁻¹) i
      have := congrArg (· * (z-x)⁻¹) j
      grind
    rw [aux]
    grind
  rw [e,kernel]
  grind

#print axioms lower
#print axioms primitive
#print axioms repeated
end Cauchy
