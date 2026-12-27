import BrouwerCompact
import BrouwerMesh
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered
namespace Brouwer
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {n m k i : Nat} {X Y Z : Nat → R} {x y z e d a b : R}
variable {A B : (Nat → R) → Prop} {f g : (Nat → R) → R} {F G : (Nat → R) → Nat → R}


def mass : Nat → (Nat → R) → R
| 0,_ => 0
| n+1,X => mass n X+X n

def vertex (j i : Nat) : R := if j=i+1 then 1 else 0

theorem vertex_inj (i j : Nat) (h : vertex (R:=R) i=vertex j) : i=j := by
  cases i <;> cases j
  · rfl
  · rename_i j; have := congrFun h j; simp [vertex] at this; grind
  · rename_i i; have := congrFun h i; simp [vertex] at this; grind
  rename_i i j; have := congrFun h i; simp [vertex] at this; grind

theorem vertex_mass (j : Nat) (l : 0<j) (u : j≤n) : mass n (vertex (R:=R) j)=1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases q : j=n+1
    · subst j
      have zero (k : Nat) (h : k≤n) : mass k (vertex (R:=R) (n+1))=0 := by
        induction k with
        | zero => rfl
        | succ k t =>
          rw [mass,t (by omega)]
          simp [vertex,show n≠k by omega]; grind
      rw [mass,zero n (by omega)]; simp [vertex]; grind
    rw [mass,ih (by omega)]
    simp [vertex,q]; grind

theorem mass_mid (n : Nat) (X Y : Nat → R) :
    2 * mass n (mid X Y)=mass n X+mass n Y := by
  induction n with
  | zero => simp [mass]; grind
  | succ n ih => simp only [mass]; have := double_mid X Y n; grind

theorem vertex_box (h : i<n+1) : Box n (vertex (R:=R) i) := by
  constructor
  · intro j l; simp [vertex,show i≠j+1 by omega]
  intro j _; unfold vertex; split <;> grind

theorem box_mid (b : Box n X) (c : Box n Y) : Box n (mid X Y) := by
  constructor
  · intro j l; have := b.1 j l; have := c.1 j l; have := double_mid X Y j; grind
  intro j l; have := b.2 j l; have := c.2 j l; have := double_mid X Y j; grind

def side (n : Nat) : Nat → (Nat → R) → Prop
| 0,X => Box n X ∧ mass n X=1
| i+1,X => Box n X ∧ X i=0

theorem side_stable (n j : Nat) : Stable center (side n j (R:=R)) := by
  apply stable; intro X Y a b
  cases j with
  | zero =>
    simp only [side] at *
    exact ⟨box_mid a.1 b.1,by have := mass_mid n X Y; grind⟩
  | succ j =>
    simp only [side] at *
    exact ⟨box_mid a.1 b.1,by have := double_mid X Y j; grind⟩

theorem side_vertex (i j : Nat) (a : i<n+1) (_ : j<n+1) (d : i≠j) :
    side n j (vertex (R:=R) i) := by
  cases j with
  | zero => exact ⟨vertex_box a, vertex_mass i (by omega) (by omega)⟩
  | succ j => exact ⟨vertex_box a, by simp [vertex,d]⟩

def lower (n : Nat) (F : (Nat → R) → Nat → R) : Nat → (Nat → R) → Prop
| 0,_ => False
| j+1,X => ∀ i, j≤i → i<n → F X i≤0

def Cloud (n : Nat) (F : (Nat → R) → Nat → R) (e : R) (X : Nat → R) :=
  Box n X ∧ (∀ i, i<n → F X i≤0) ∧
  ∀ i, i<n → ∃ Y, Box n Y ∧ Near n e X Y ∧ 0<F Y i

theorem cloud (hc : CompleteUnit R)
    (base : ∀ X, Box n X → (∀ i, i<n → F X i≤0) → mass n X≠1)
    (low : ∀ X, Box n X → ∀ i, i<n → X i=0 → F X i≤0)
    (p : 0<e) : ∃ X, Cloud n F e X := by
  let vs := frame (vertex (R:=R)) (n+1)
  have b : Every (Box n) vs := by
    intro X u; obtain ⟨i,j,rfl⟩ := (frame_mem _).mp u; exact vertex_box j
  have t : Tight n 1 vs := by
    intro X u Y v i j; have := (b X u).2 i j; have := (b Y v).2 i j; grind
  have h (m : Nat) : mesh center vs.length m vs (test (lower n F) (n+1))=true := by
    rw [show vs.length=n+1 from frame_length _ _]
    refine sperner center vertex vertex_inj (side n) (fun _ _ => side_stable _ _)
      side_vertex (fun _ p => p) (by intro X i j k; omega) ?_ m
    intro j l X w
    cases j with
    | zero =>
      intro z
      exact base X w.1 (fun i u => z i (Nat.zero_le i) u) w.2
    | succ j =>
      intro g i d a
      by_cases q : j=i
      · subst i; exact low X w.1 j a w.2
      exact g i (by omega) a
  obtain ⟨ys,q,a,w⟩ := fine hc t p h
  have c := w _ (stable (fun _ _ => box_mid)) b
  have z : ∀ X, ¬ lower n F 0 X := fun _ h => h
  obtain ⟨X,x,v,_⟩ := test_get z q 0 (by omega)
  refine ⟨X,c X x,fun i j => v i (Nat.zero_le i) j,?_⟩
  intro i j
  obtain ⟨Y,y,u,d⟩ := test_get z q (i+1) (by omega)
  refine ⟨Y,c Y y,a _ x _ y,?_⟩
  by_cases r : 0<F Y i
  · exact r
  apply False.elim; apply d
  intro k l s
  by_cases p : k=i
  · subst k; grind
  exact u k (by omega) s

theorem simplex (hc : CompleteUnit R) (cont : ContinuousOn n (Box n) F)
    (base : ∀ X, Box n X → (∀ i, i<n → F X i≤0) → mass n X≠1)
    (low : ∀ X, Box n X → ∀ i, i<n → X i=0 → F X i≤0) :
    ∃ X, Box n X ∧ ∀ i, i<n → F X i=0 := by
  obtain ⟨X,b,a⟩ := cluster hc (Cloud n F) (fun _ _ g => g.1)
    (by
      intro d e Y _ l h
      refine ⟨h.1,h.2.1,?_⟩
      intro i j; obtain ⟨Z,z,k,p⟩ := h.2.2 i j
      exact ⟨Z,z,k.mono l,p⟩) (fun _ p => cloud hc base low p)
  refine ⟨X,b,?_⟩
  intro i j
  have both (e : R) (ep : 0<e) : -e≤F X i ∧ F X i≤e := by
    obtain ⟨d,l,u⟩ := cont X b e ep
    let r := d*(2:R)⁻¹
    have rp : 0<r := mul_pos l (inv_pos_iff.mpr (by grind))
    have t : r+r=d := by
      have := Field.mul_inv_cancel (show (2:R)≠0 by grind)
      unfold r; grind
    obtain ⟨Y,⟨y,v,w⟩,s⟩ := a r rp
    obtain ⟨Z,z,g,p⟩ := w i j
    have := u Y y (s.mono (by grind)) i j
    have := u Z z ((s.tri g).mono (by grind)) i j
    have := v i j; grind
  have p := Field.mul_inv_cancel (show (2:R)≠0 by grind)
  by_cases h : 0<F X i
  · have := both _ (mul_pos h (inv_pos_iff.mpr (show (0:R)<2 by grind))); grind
  by_cases l : 0< -F X i
  · have := both _ (mul_pos l (inv_pos_iff.mpr (show (0:R)<2 by grind))); grind
  grind

#print axioms simplex
end Brouwer
