import BrouwerSperner
import BrouwerBasic
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered
namespace Brouwer
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {n m k i : Nat} {X Y Z : Nat → R} {x y z e d a b : R}
variable {A B : (Nat → R) → Prop} {f g : (Nat → R) → R} {F G : (Nat → R) → Nat → R}

variable {xs ys : List (Nat → R)} {P : List (Nat → R) → Bool}

def mid (X Y : Nat → R) := fun i => (X i+Y i)*(2:R)⁻¹

theorem double_mid (X Y : Nat → R) (i : Nat) : 2*mid X Y i=X i+Y i := by
  have := Field.mul_inv_cancel (show (2:R)≠0 by grind)
  unfold mid; grind

def center : List (Nat → R) → Nat → R
| [] => fun _ => 0
| [X] => X
| X::Y::xs => mid X (center (Y::xs))

theorem stable (h : ∀ X Y, A X → A Y → A (mid X Y)) : Stable center A := by
  intro xs s a
  induction xs with
  | nil => contradiction
  | cons X xs ih =>
    have b := a X (by simp)
    cases xs with
    | nil => exact b
    | cons Y xs =>
      rw [center]
      exact h _ _ b (ih (by simp) (a.sub (by intro x l; simp [l])))

theorem near_stable (n : Nat) (d : R) (X : Nat → R) : Stable center (Near n d X) := by
  apply stable; intro Y Z a b i j
  have := a i j; have := b i j; have := double_mid Y Z i
  grind

def Tight (n : Nat) (d : R) (xs : List (Nat → R)) :=
  ∀ X∈xs, ∀ Y∈xs, Near n d X Y

theorem Tight.sub (p : Tight n d xs) (h : ys ⊆ xs) : Tight n d ys :=
  fun _ a _ b => p _ (h a) _ (h b)

def share (k : Nat) : R := (2:R)⁻¹^(k+1)

theorem share_info (k : Nat) : 0<share k (R:=R) ∧ share k (R:=R)<1 ∧
    2*share (k+1) (R:=R)=share k := by
  have t := Field.mul_inv_cancel (show (2:R)≠0 by grind)
  have h (j : Nat) : 2*share (j+1) (R:=R)=share j := by
    unfold share; rw [Semiring.pow_succ]; grind
  refine ⟨?_,?_,h k⟩
  · induction k with
    | zero => unfold share; rw [Semiring.pow_one]; grind
    | succ k ih => have := h k; grind
  · induction k with
    | zero => unfold share; rw [Semiring.pow_one]; grind
    | succ k ih => have := h k; grind

theorem center_close (p : 0≤d) (l : xs.length≤k) (t : Tight n d xs) (a : X∈xs) :
    Near n ((1-share k)*d) X (center xs) := by
  induction k generalizing xs with
  | zero => have : xs=[] := List.length_eq_zero_iff.mp (by omega); simp [this] at a
  | succ k ih =>
    obtain ⟨b,c,j⟩ := share_info (R:=R) k
    have jd : 2 * share (k+1) * d = share k * d := congrArg (· * d) j
    have := mul_le_mul_of_nonneg_right (le_of_lt c) p
    cases xs with
    | nil => contradiction
    | cons Y xs =>
      cases xs with
      | nil =>
        simp at a
        rw [a,center]
        exact Near.refl (mul_nonneg (by have := (share_info (R:=R) (k+1)).2.1; grind) p)
      | cons Z xs =>
        rw [center]
        have sub : Z::xs ⊆ Y::Z::xs := by intro x q; simp [q]
        have tc := t.sub sub
        have lt : (Z::xs).length≤k := by simp at l ⊢; omega
        rcases List.mem_cons.mp a with rfl|a
        · have m := near_stable n d X (Z::xs) (by simp) (fun _ y => t X (by simp) _ (sub y))
          intro i u; have := m i u; have := double_mid X (center (Z::xs)) i
          grind
        have r := ih lt tc a
        have v := t X (sub a) Y (by simp)
        intro i u; have := r i u; have := v i u; have := double_mid Y (center (Z::xs)) i
        grind

theorem refined (p : 0≤d) (l : xs.length≤k) (t : Tight n d xs)
    (h : subdiv center xs.length xs P=true) :
    ∃ ys, ys.length=xs.length ∧ P ys=true ∧ Tight n ((1-share k)*d) ys ∧
      ∀ A, Stable center A → Every A xs → Every A ys := by
  suffices w : ∀ j, ∀ xs : List (Nat → R), ∀ P, xs.length=j → j≤k → Tight n d xs →
      subdiv center j xs P=true →
      ∃ ys, ys.length=j ∧ P ys=true ∧ Tight n ((1-share k)*d) ys ∧
        ∀ A, Stable center A → Every A xs → Every A ys from w _ xs P rfl l t h
  intro j
  induction j with
  | zero =>
    intro zs Q a _ _ q
    have z := List.length_eq_zero_iff.mp a; subst zs
    exact ⟨[],rfl,q,by intro X m; contradiction,fun _ _ e => e⟩
  | succ j ih =>
    intro zs Q a b c q
    rw [subdiv] at q
    obtain ⟨us,s,o⟩ := cob_get q
    obtain ⟨vs,r,u,v,g⟩ := ih us _ (by have := s.len; omega) (by omega) (c.sub s.sub) o
    have ne : zs≠[] := by intro i; simp [i] at a
    refine ⟨center zs::vs,by simp [r],u,?_,?_⟩
    · have W := g _ (near_stable n ((1-share k)*d) (center zs))
        (fun _ y => (center_close p (show zs.length≤k by omega) c (s.sub y)).symm)
      intro X x Y y
      rcases List.mem_cons.mp x with rfl|x <;> rcases List.mem_cons.mp y with rfl|y
      · exact Near.refl (mul_nonneg (by have := (share_info (R:=R) k).2.1; grind) p)
      · exact W _ y
      · exact (W _ x).symm
      · exact v _ x _ y
    intro A S E X m
    rcases List.mem_cons.mp m with rfl|m
    · exact S zs ne E
    exact g A S (E.sub s.sub) _ m

theorem fine (hc : CompleteUnit R) (t : Tight n 1 xs) (p : 0<e)
    (h : ∀ m, mesh center xs.length m xs P=true) :
    ∃ ys, P ys=true ∧ Tight n e ys ∧
      ∀ A, Stable center A → Every A xs → Every A ys := by
  let k := xs.length
  let D := fun (m : Nat) => (1-share k (R:=R))^m
  obtain ⟨a,b,_⟩ := share_info (R:=R) k
  have pos (m : Nat) : 0<D m := (Transient.powBound a b m).1
  obtain ⟨m,w⟩ := Transient.geometric hc a b (zero_lt_one (R:=R)) (fun m => 1-D m)
    (by intro m; have := pos m; unfold D at *; grind) e p
  have u : D m≤e := by have := (w m (by omega)).2; grind
  suffices j : ∀ r, ∃ ys, P ys=true ∧ Tight n (D r) ys ∧
      ∀ A, Stable center A → Every A xs → Every A ys by
    obtain ⟨ys,q,z,y⟩ := j m
    exact ⟨ys,q,fun _ c _ v => (z _ c _ v).mono u,y⟩
  intro r
  have J : ∀ i j, i+j=r → ∃ zs, zs.length=k ∧ mesh center k j zs P=true ∧ Tight n (D i) zs ∧
      ∀ A, Stable center A → Every A xs → Every A zs := by
    intro i; induction i with
    | zero =>
      intro j _
      exact ⟨xs,rfl,h j,by unfold D; rw [Semiring.pow_zero]; exact t,fun _ _ v => v⟩
    | succ i ih =>
      intro j l
      obtain ⟨zs,d,q,z,g⟩ := ih (j+1) (by omega)
      rw [mesh] at q
      obtain ⟨us,s,v,c,o⟩ := refined (le_of_lt (pos i)) (show zs.length≤k by omega) z
        (P:=fun ys => mesh center k j ys P) (by rw [d]; exact q)
      have r0 : D (i+1)=(1-share k)*D i := by unfold D; rw [Semiring.pow_succ]; grind
      exact ⟨us,s.trans d,v,by rw [r0]; exact c,fun A S E => o A S (g A S E)⟩
  obtain ⟨ys,_,q,z,y⟩ := J r 0 (by omega)
  exact ⟨ys,q,z,y⟩

#print axioms fine
end Brouwer
