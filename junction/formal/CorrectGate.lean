import CorrectSwitch
import CorrectCase
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open Upper Short InverseArm YLow
namespace Correct
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
open Short.Vol
namespace Gate
variable {f : R → R → R} {d L K y : R}
def Winner (f : R → R) (r : R) := 0≤r ∧ ∀ t, 0≤t → f r≤f t
def Lip (f : R → R → R) (K L : R) :=
  ∀ y z, Inside 1 y → Inside 1 z → y≤z → ∀ r, Inside L r →
    -(K*(z-y))≤f z r-f y r ∧ f z r-f y r≤K*(z-y)
def Side (f : R → R → R) (a b c d y : R) :=
  ∃ x, a≤x ∧ x≤b ∧ ∀ t, c≤t → t≤d → f y x<f y t
structure Contest (f : R → R → R) (K L : R) : Prop where
  kp : 0<K
  bounded : Lip f K L
  diff : ∀ y, Inside 1 y → ∃ q, Short.D (f y) q
  rise : ∀ y, Inside 1 y → ∀ t, L≤t → f y L≤f y t
namespace Contest
variable (h : Contest f K L)
include h
theorem close (hc : CompleteUnit R) {a b c : R} (i : Inside 1 y) (l : 0≤a)
    (u : b≤L) (g : 0≤c) (j : c<d) (k : d≤L) (z : Side f a b c d y) :
    ∃ e, 0<e ∧ ∀ t, Inside 1 t → y-e<t → t<y+e → Side f a b c d t := by
  obtain ⟨x,p,q,v⟩ := z
  obtain ⟨_,s⟩ := h.diff y i
  obtain ⟨r,m,n,o⟩ := s.minimum hc g j
  obtain ⟨e,eq⟩ := divide (show 0<2*K by have := h.kp;grind) (f y r-f y x)
  have ep : 0<e := (mul_lt_mul_iff_of_pos_left (show 0<2*K by have := h.kp;grind)).mp
    (by have := v r m n;grind)
  refine ⟨e,ep,?_⟩
  intro t ht lt rt
  refine ⟨x,p,q,?_⟩
  intro w m n
  have := o w m n
  have xx : Inside L x := ⟨by grind,by grind⟩
  have ww : Inside L w := ⟨by grind,by grind⟩
  by_cases e0 : t≤y
  · have := h.bounded t y ht i e0 x xx
    have := h.bounded t y ht i e0 w ww
    have := (mul_lt_mul_iff_of_pos_left h.kp).mpr lt
    grind
  have := h.bounded y t i ht (by grind) x xx
  have := h.bounded y t i ht (by grind) w ww
  have := (mul_lt_mul_iff_of_pos_left h.kp).mpr rt
  grind

omit h in
theorem oppose {a b c : R} (p : Side f a b c d y) (q : Side f c d a b y) : False := by
  obtain ⟨x,i,j,v⟩ := p
  obtain ⟨z,l,m,u⟩ := q
  have := v _ l m
  have := u _ i j
  grind

theorem pivot (hc : CompleteUnit R) (p : 0<d) (q : d<L)
    (a : Side f 0 d d L 0) (b : Side f d L 0 d 1) :
    ∃ y r s, Inside 1 y ∧ r≤d ∧ d≤s ∧ Winner (f y) r ∧ Winner (f y) s := by
  let S := fun y => Inside 1 y ∧ Side f 0 d d L y
  obtain ⟨y,i,u,v⟩ := Coexist.sup hc zero_lt_one S
    ⟨⟨le_refl _,zero_le_one⟩,a⟩ (fun _ t => t.1)
  have r : ¬ Side f d L 0 d y := by
    intro e
    obtain ⟨z,k,t⟩ := h.close hc i (le_of_lt p) (le_refl _) (le_refl _) p (le_of_lt q) e
    obtain ⟨x,j,l⟩ := v z k
    exact oppose j.2 (t x j.1 l (by have := u x j;grind))
  have hi : y<1 := by have := i.2;grind
  have l : ¬ Side f 0 d d L y := by
    intro e
    obtain ⟨z,k,t⟩ := h.close hc i (le_refl _) (le_of_lt q) (le_of_lt p) q (le_refl _) e
    obtain ⟨x,o,m,w⟩ := smaller k (show 0<1-y by grind)
    have j : Inside 1 (y+x) := ⟨by have := i.1;grind,by grind⟩
    have := u _ ⟨j,t _ j (by grind) (by grind)⟩
    grind
  obtain ⟨_,g⟩ := h.diff y i
  obtain ⟨x,lo,xu,m⟩ := g.minimum hc (le_refl _) p
  obtain ⟨z,zl,zu,n⟩ := g.minimum hc (le_of_lt p) q
  have eq : f y x=f y z := by
    by_cases e : f y x<f y z
    · exact False.elim (l ⟨x,lo,xu,fun t k j => lt_of_lt_of_le e (n t k j)⟩)
    by_cases e : f y z<f y x
    · exact False.elim (r ⟨z,zl,zu,fun t k j => lt_of_lt_of_le e (m t k j)⟩)
    grind
  have g (t : R) (k : 0≤t) : f y x≤f y t := by
    by_cases l : t≤d
    · exact m t k l
    rw [eq]
    by_cases j : t≤L
    · exact n t (by grind) j
    exact le_trans (n L (le_of_lt q) (le_refl _)) (h.rise y i _ (by grind))
  exact ⟨y,x,z,i,xu,zl,⟨lo,g⟩,⟨by grind,fun t k => by rw [←eq];exact g t k⟩⟩
#print axioms pivot
end Contest
end Gate
end Correct
