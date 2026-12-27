import FixedMatrix
import FixedUniform
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper Mixture Critical
namespace Fixed
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {d m n : Nat} {B C D a x y : R} {p q f g : R → R}
open FirstStep Transient Degree
variable {δ A r t : R}
variable {w : R}

theorem reflect (h : Bound d B f) : Bound d (3^d*B) (fun x => f (1-x)) := by
  induction d generalizing f with
  | zero =>
    obtain ⟨u,l,r,j⟩ := h
    exact ⟨u,by grind,by grind,fun _ => j _⟩
  | succ d ih =>
    obtain ⟨u,q,l,r,b,e⟩ := h
    have c := ih b
    have s := mul_le_mul_of_nonneg_right (power3 (R:=R) d) (bpos b)
    simp only [e]
    rw [Semiring.pow_succ]
    exact mono (plus (Universal.constant _ l r) (diffB (bpos c) c)) (by grind)

theorem powerPos (u : 0 < δ) (i : Nat) : 0 < δ^i := by
  induction i with
  | zero => grind
  | succ i ih => rw [Semiring.pow_succ]; exact mul_pos ih u

theorem powerMul (a b : R) (i : Nat) : (a*b)^i=a^i*b^i := by
  induction i with
  | zero => grind
  | succ i ih =>
    rw [Semiring.pow_succ (a*b),Semiring.pow_succ a,Semiring.pow_succ b,ih]; grind

theorem slot (a : 0 < A) (p : 0 < δ) (i : Nat) (b : B ≤ A*δ^i) (l : -B ≤ x) (r : x ≤ B) :
    -A ≤ x/δ^i ∧ x/δ^i ≤ A ∧ ∀ y, x/δ^i*(δ*y)^i = y^i*x := by
  have h := powerPos p i
  have e := denom (x:=x) h
  refine ⟨(mul_le_mul_iff_of_pos_right h).mp (by grind),(mul_le_mul_iff_of_pos_right h).mp (by grind),?_⟩
  intro y
  rw [powerMul]; have := congrArg (· * y^i) e; grind

theorem encode (a : 0 < A) (p : 0 < δ) (i n : Nat) :
    ∃ w : R, 0 < w ∧ ∀ f, Bound n w f → ∃ u : Nat → R,
      (∀ j ∈ List.range' i (n+1), -A ≤ u j ∧ u j ≤ A) ∧
      ∀ y, total (List.range' i (n+1)) (fun j => u j*(δ*y)^j) = y^i*f y := by
  induction n generalizing i with
  | zero =>
    refine ⟨_,mul_pos a (powerPos p i),?_⟩
    intro f h
    obtain ⟨x,l,r,e⟩ := h
    obtain ⟨u,v,b⟩ := slot a p i (le_refl _) l r
    refine ⟨fun _ => x/δ^i,fun _ _ => ⟨u,v⟩,?_⟩
    intro y; rw [List.range'_succ,List.range'_zero,total,total,b,e]; grind
  | succ n ih =>
    obtain ⟨w,wp,k⟩ := ih (i+1)
    obtain ⟨b,bp,bw,bi⟩ := smaller wp (mul_pos a (powerPos p i))
    refine ⟨b,bp,?_⟩
    intro f h
    obtain ⟨x,q,l,r,hq,e⟩ := h
    obtain ⟨v,vb,ev⟩ := k q (mono hq (le_of_lt bw))
    obtain ⟨u,s,c⟩ := slot a p i (le_of_lt bi) l r
    let g := fun j => if j=i then x/δ^i else v j
    have other (j : Nat) (h : j ∈ List.range' (i+1) (n+1)) : g j = v j := by
      simp only [List.mem_range',Nat.one_mul] at h
      obtain ⟨_,_,_⟩ := h
      unfold g; rw [if_neg (by omega)]
    rw [List.range'_succ]
    refine ⟨g,?_,?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl|hj
      · simp only [g,if_pos rfl]; exact ⟨u,s⟩
      rw [other _ hj]; exact vb _ hj
    · intro y
      have z : total (List.range' (i+1) (n+1)) (fun j => g j*(δ*y)^j) =
          total (List.range' (i+1) (n+1)) (fun j => v j*(δ*y)^j) := by
        apply congrTotal; intro j hj; rw [other j hj]
      rw [total,z,ev,show g i=x/δ^i by unfold g; rw [if_pos rfl],c,e,Semiring.pow_succ]
      grind

theorem code (a : 0 < A) (p : 0 < δ) (n : Nat) :
    ∃ w : R, 0 < w ∧ ∀ f, Bound n w f → ∃ u : Nat → R,
      (∀ j ∈ tail (n+1), -A ≤ u j ∧ u j ≤ A) ∧
      ∀ y, total (tail (n+1)) (fun j => u j*(δ*y)^j) = y*f (1-y) := by
  obtain ⟨b,bp,u⟩ := encode a p 1 n
  obtain ⟨w,wp,h⟩ := tiny ((3:R)^n) bp
  refine ⟨w,wp,?_⟩
  intro f k
  obtain ⟨g,gb,eg⟩ := u _ (mono (reflect k) (by grind))
  exact ⟨g,gb,fun y => by unfold tail; rw [eg]; grind⟩

end Fixed
