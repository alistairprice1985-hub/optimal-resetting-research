import CauchyPrimitive
open Std Lean.Grind
namespace Cauchy
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
variable {F A : Type} [Field F]

/-- Finite linear combination of powers (z-x)^(-j) with j ≥ 2.
All equalities on the complement of the supplied list. -/
inductive NoSimple (nodes : List F) : (F → F) → Prop where
 | zero : NoSimple nodes (fun _ => 0)
 | power (a : F) (h : a ∈ nodes) (j : Nat) :
    NoSimple nodes (fun z => ((z-a)⁻¹)^(j+2))
 | add {f g} (p : NoSimple nodes f) (q : NoSimple nodes g) :
    NoSimple nodes (fun z => f z + g z)
 | scale (c : F) {f} (p : NoSimple nodes f) :
    NoSimple nodes (fun z => c * f z)
 | eq {f g} (p : NoSimple nodes f) (e : ∀ z, z ∉ nodes → f z = g z) :
    NoSimple nodes g

def slope (xs : List F) (z : F) := recip xs z * pick xs (fun a _ => (a-z)⁻¹)

variable {nodes : List F}
theorem slope_perm {xs ys : List F} (p : xs.Perm ys) : slope xs = slope ys := by
  funext z
  unfold slope
  rw [recip_perm p,pick_perm p _ (fun _ _ _ _ => rfl)]

theorem sep {x y z : F} (u : z ≠ x) (v : z ≠ y) :
    (z-x)⁻¹ - (z-y)⁻¹ = (x-y) * ((z-x)⁻¹ * (z-y)⁻¹) := by
  have := congrArg (· * (z-y)⁻¹) (Field.mul_inv_cancel (show z-x ≠ 0 by grind))
  have := congrArg (· * (z-x)⁻¹) (Field.mul_inv_cancel (show z-y ≠ 0 by grind))
  grind

theorem inverse_flip {x z : F} (u : z ≠ x) : (x-z)⁻¹ = -(z-x)⁻¹ := by
  have := congrArg (· * (x-z)⁻¹) (Field.mul_inv_cancel (show z-x ≠ 0 by grind))
  have := congrArg (· * (z-x)⁻¹) (Field.mul_inv_cancel (show x-z ≠ 0 by grind))
  grind

theorem slope_step {x y z : F} (u : z ≠ x) (v : z ≠ y) (ne : x ≠ y) (xs : List F) :
    (x-y)⁻¹ * (slope (x::xs) z + (-1) * slope (y::xs) z) = slope (x::y::xs) z := by
  have i : (x-y)⁻¹ * ((z-x)⁻¹ - (z-y)⁻¹) = ((z-x)⁻¹ * (z-y)⁻¹) := by
    rw [sep u v,←Semiring.mul_assoc,Field.inv_mul_cancel (show x-y ≠ 0 by grind)]
    grind
  have := congrArg (· * (recip xs z * ((x-z)⁻¹ + (y-z)⁻¹ + pick xs (fun a _ => (a-z)⁻¹)))) i
  simp only [slope,recip,pick,inverse_flip u,inverse_flip v] at this ⊢
  grind

theorem all_equal (xs : List F) (x : F) (p : ∀ y ∈ xs, y=x) :
    ∃ c : F, ∀ z : F, z ≠ x → recip xs z = ((z-x)⁻¹)^xs.length ∧
      pick xs (fun a _ => (a-z)⁻¹) = c * (z-x)⁻¹ := by
  induction xs with
  | nil =>
    refine ⟨0,fun z _ => ?_⟩
    simp only [recip,pick,List.length_nil,Semiring.pow_zero]; grind
  | cons y ys ih =>
    obtain ⟨c,h⟩ := ih (fun a ha => p a (List.mem_cons_of_mem y ha))
    have e := p y (by simp)
    subst y
    refine ⟨c-1,fun z hz => ?_⟩
    rw [recip,pick,List.length_cons,Semiring.pow_succ,(h z hz).1,(h z hz).2,inverse_flip hz]
    grind

theorem slope_free (n : Nat) (xs : List F) (len : xs.length ≤ n)
    (sub : ∀ x ∈ xs, x ∈ nodes) : NoSimple nodes (slope xs) := by
  induction n generalizing xs with
  | zero =>
    have : xs = [] := List.length_eq_zero_iff.mp (by omega)
    subst xs
    apply NoSimple.zero.eq
    intro z _
    simp only [slope,pick,recip]; grind
  | succ n ih =>
    cases xs with
    | nil =>
      apply NoSimple.zero.eq
      intro z _
      simp only [slope,pick,recip]; grind
    | cons x xs =>
      have hx := sub x (by simp)
      by_cases h : ∃ y ∈ xs, x ≠ y
      · obtain ⟨y,hy,ne⟩ := h
        have hy' := sub y (List.mem_cons_of_mem x hy)
        obtain ⟨a,b,e⟩ := List.mem_iff_append.mp hy
        have p : xs.Perm (y::(a++b)) := e ▸ List.perm_middle
        have l := p.length_eq
        simp only [List.length_cons] at len l
        have i := ih (x::(a++b)) (by rw [List.length_cons]; omega)
          (fun q hq => sub q ((p.cons x).mem_iff.mpr (by
            simp only [List.mem_cons] at hq ⊢; grind)))
        have j := ih (y::(a++b)) (by rw [List.length_cons]; omega)
          (fun q hq => sub q (List.mem_cons_of_mem x (p.mem_iff.mpr hq)))
        rw [slope_perm (p.cons x)]
        apply (NoSimple.scale (x-y)⁻¹ (i.add (NoSimple.scale (-1) j))).eq
        intro z hz
        exact slope_step (z:=z) (x:=x) (y:=y) (fun e => hz (e.symm ▸ hx)) (fun e => hz (e.symm ▸ hy')) ne _
      · obtain ⟨c,u⟩ := all_equal (x::xs) x (by
          intro y hy
          rcases List.mem_cons.mp hy with rfl|hy
          · rfl
          · by_cases v : x = y
            · exact v.symm
            · exact False.elim (h ⟨y,hy,v⟩))
        apply (NoSimple.scale c (NoSimple.power x hx xs.length)).eq
        intro z hz
        have v := u z (fun e => hz (e.symm ▸ hx))
        rw [slope,v.1,v.2,List.length_cons,Semiring.pow_succ _ (xs.length+1)]
        grind
theorem NoSimple.pickSum (xs : List A) (u : A → List A → F → F)
    (h : ∀ a ys, xs.Perm (a::ys) → NoSimple nodes (u a ys)) :
    NoSimple nodes (fun z => pick xs (fun a ys => u a ys z)) := by
  induction xs generalizing u with
  | nil => exact NoSimple.zero
  | cons x xs ih =>
    exact (h x xs (.refl _)).add (ih (fun a ys => u a (x::ys))
      (fun a ys p => h a _ ((p.cons x).trans (.swap _ _ _))))

theorem simple_base (n : Nat) (xs : List F) (h : ∀ x ∈ xs, x ∈ nodes) :
    NoSimple nodes (kernel [] n xs) := by
  let c := minor (rows ([]:List F) n) (xs.drop 1)
  apply NoSimple.eq (NoSimple.scale c (slope_free _ xs (Nat.le_refl _) h))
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
  rw [e,slope]
  grind


theorem kernel_free (bs : List F) (n : Nat) (xs : List F)
    (h : ∀ b ∈ bs, ∀ x ∈ xs, b+x ≠ 0) (sub : ∀ x ∈ xs, x ∈ nodes) :
    NoSimple nodes (kernel bs n xs) := by
  induction bs generalizing n xs with
  | nil => exact simple_base n xs sub
  | cons b bs ih =>
    have t : ∀ a ∈ bs, ∀ x ∈ xs, a+x ≠ 0 :=
      fun a ha => h a (List.mem_cons_of_mem b ha)
    have u := ih (n+1) xs t sub
    have v : NoSimple nodes (fun z => pick xs (fun x ys => (b+x)⁻¹ * kernel bs n ys z)) := by
      apply NoSimple.pickSum xs (fun x ys z => (b+x)⁻¹ * kernel bs n ys z)
      intro x ys p
      exact NoSimple.scale _ (ih n ys (fun a ha y hy => t a ha y (rest p y hy))
        (fun y hy => sub y (rest p y hy)))
    apply (u.add v).eq
    intro z hz
    exact (lower b bs n xs z (h b (by simp)) (fun e => hz (sub z e))).symm

/-- The paper's sign convention and arbitrary scalar normalization. -/
theorem no_residue (bs : List F) (n : Nat) (xs : List F) (c : F)
    (h : ∀ b ∈ bs, ∀ x ∈ xs, b+x ≠ 0) :
    NoSimple xs (fun z => roots bs z * recip xs z *
      pick xs (fun x ys => (c * minor (rows bs n) ys) / (z-x))) := by
  apply (NoSimple.scale (-c) (kernel_free bs n xs h (fun _ e => e))).eq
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


#print axioms no_residue
end Cauchy
