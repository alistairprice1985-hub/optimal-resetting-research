import OpticGlue
import OpticFinal
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Bridge
namespace Optical
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y : R} {n k j i : Nat}
  {p q : Nat → R} {u v z U V W : C R}
open Short.RI Short.Vol
variable {js : List (Tile R)} {K : R} {f : Stage R}
theorem Layout.length (h : Layout f l a t b js) :
    ∀ J ∈ js,0≤J.len := by
  induction js generalizing f l a with
  | nil => intro J j;cases j
  | cons J js ih =>
    rw [Layout] at h
    intro j r
    rcases List.mem_cons.mp r with rfl|i
    · exact h.1.len
    exact ih h.2.2.2 j i

theorem Fitted.congr {u v : R → R} (h : Fitted B L js u) (i : ∀ x,0<x → u x=v x) :
    Fitted B L js v := by
  induction js generalizing u v with
  | nil => rw [Fitted] at h ⊢;intro t a b;rw [←i t a,h t a b]
  | cons J js ih =>
    rw [Fitted] at h ⊢
    refine ⟨h.1,?_,ih h.2.2 ?_⟩
    · intro x z k;rw [←i x z,h.2.1 x z k]
    intro x z;exact i _ (by have := h.1;grind)

noncomputable def profile (B : R) : List (Tile R) → R → R
  | [] => fun _ => B*1024
  | J::js => glue J.len (fun t => B*(J.σ t*J.σ t)) (profile B js)
theorem speedProfile (j : ∀ J ∈ js,0≤J.len) (h : ∀ J ∈ js, Calibrated J y)
    (i : Range js x 1) (xp : 0≤x) (l : 1≤B)
    (m : 4≤B*x^2) (u : 1024*B≤K) (L : R) :
    Window (width js+L) K (profile B js) ∧ Fitted B L js (profile B js) := by
  classical
  induction js with
  | nil =>
    rw [profile,width,Fitted]
    exact ⟨⟨regularC _,fun _ _ => by grind⟩,fun _ _ _ => rfl⟩
  | cons J js ih =>
    have v := ih (fun T n => j T (List.mem_cons.mpr (Or.inr n)))
      (fun T n => h T (List.mem_cons.mpr (Or.inr n)))
      (fun T n => i T (List.mem_cons.mpr (Or.inr n)))
    have nn := j J (List.mem_cons.mpr (Or.inl rfl))
    have g := (h J (List.mem_cons.mpr (Or.inl rfl))).1
    let p := fun t => B*(J.σ t*J.σ t)
    have a : Window J.len K p := by
      refine ⟨(g.mul g).scale B,?_⟩
      intro t z
      have b := i J (List.mem_cons.mpr (Or.inl rfl)) t z.1 z.2
      have k := mul_le_mul_of_nonneg_left (powWeak xp b.1 2) (show 0≤B by grind)
      have r := mul_le_mul_of_nonneg_left (powWeak (show 0≤J.σ t by grind) b.2 2) (show 0≤B by grind)
      unfold p;grind
    rw [width,Semiring.add_assoc,profile,Fitted]
    refine ⟨a.cat v.1,nn,?_,?_⟩
    · intro x j k
      unfold glue;rw [if_pos k];grind
    apply v.2.congr
    intro x xp
    unfold glue
    rw [if_neg (show ¬J.len+x<J.len by grind),show J.len+x-J.len=x by grind]
#print axioms speedProfile
end Optical
