import ReflectCalc
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace Reflect
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v w A B C H K L M N P Q S T V W X Y Z δ α β γ ε ρ σ p q : R}
variable {j i n m k l : Nat} {f g F G U J : R → R}
open Moments Short


/-- Weak alternating samples ending at a nonpositive value. -/
def Last (f : R → R) := ∃ x, 0<x ∧ f x≤0
def Two (f : R → R) := ∃ x y, 0<x ∧ x<y ∧ 0≤f x ∧ f y≤0
def Three (f : R → R) := ∃ x y z, 0<x ∧ x<y ∧ y<z ∧ f x≤0 ∧ 0≤f y ∧ f z≤0

structure Step (f g : R → R) : Prop where
  eq : ∃ v:R → R, ∃ a:R, 0<a ∧ D f v ∧ v 0=0 ∧ D v (fun x => a*g x)

namespace Step
variable (d₀ : Step f g) (hc : CompleteUnit R)
include d₀ hc

theorem last (j₀ : Last f) (l : 0≤f 0) : Last g := by
  obtain ⟨v,a,p,d,z,h⟩ := d₀.eq
  obtain ⟨x,i,j⟩ := j₀
  obtain ⟨y,u,_,q⟩ := locateDown hc d (le_refl _) i (le_trans j l)
  obtain ⟨k,t,_,s⟩ := locateDown hc h (le_refl _) u (by grind)
  exact ⟨k,t,(mul_le_mul_iff_of_pos_left p).mp (by grind)⟩

theorem two (j₀ : Two f) (l : f 0≤0) : Two g := by
  obtain ⟨v,a,p,d,z,h⟩ := d₀.eq
  obtain ⟨x,y,i,j,u,q⟩ := j₀
  obtain ⟨b,b₁,b₂,b₃⟩ := locateUp hc d (le_refl _) i (by grind)
  obtain ⟨c,c₁,c₂,c₃⟩ := locateDown hc d (le_of_lt i) j (by grind)
  obtain ⟨t,t₁,t₂,t₃⟩ := locateUp hc h (le_refl _) b₁ (by grind)
  obtain ⟨s,s₁,s₂,s₃⟩ := locateDown hc h (le_of_lt b₁) (by grind : b<c) (by grind)
  exact ⟨t,s,t₁,lt_trans t₂ s₁,(mul_le_mul_iff_of_pos_left p).mp (by grind),
    (mul_le_mul_iff_of_pos_left p).mp (by grind)⟩

theorem three (j₀ : Three f) (l : 0≤f 0) : Three g := by
  obtain ⟨v,a,p,d,z₀,h⟩ := d₀.eq
  obtain ⟨x,y,z,i,j,k,u,q,m⟩ := j₀
  obtain ⟨a',a₁,a₂,a₃⟩ := locateDown hc d (le_refl _) i (by grind)
  obtain ⟨b,b₁,b₂,b₃⟩ := locateUp hc d (le_of_lt i) j (by grind)
  obtain ⟨c,c₁,c₂,c₃⟩ := locateDown hc d (by grind : 0≤y) k (by grind)
  obtain ⟨r,r₁,r₂,r₃⟩ := locateDown hc h (le_refl _) a₁ (by grind)
  obtain ⟨t,t₁,t₂,t₃⟩ := locateUp hc h (le_of_lt a₁) (by grind : a'<b) (by grind)
  obtain ⟨s,s₁,s₂,s₃⟩ := locateDown hc h (by grind : 0≤b) (by grind : b<c) (by grind)
  exact ⟨r,t,s,r₁,lt_trans r₂ t₁,lt_trans t₂ s₁,(mul_le_mul_iff_of_pos_left p).mp (by grind),
    (mul_le_mul_iff_of_pos_left p).mp (by grind),(mul_le_mul_iff_of_pos_left p).mp (by grind)⟩
end Step
variable {T₀ : Nat → R → R}
structure Tower (T₀ : Nat → R → R) : Prop where
  start : ∀ x, 0<T₀ 0 x
  link : ∀ i, Step (T₀ (i+1)) (T₀ i)

namespace Tower
variable (t₀ : Tower T₀) (hc : CompleteUnit R)
include t₀ hc

theorem last (q : Last (T₀ n)) : ∃ i, i≤n ∧ T₀ i 0<0 := by
  induction n with
  | zero => obtain ⟨x,_,j⟩ := q;have := t₀.start x;grind
  | succ n ih =>
    by_cases u : 0≤T₀ (n+1) 0
    · obtain ⟨i,a,l⟩ := ih ((t₀.link n).last hc q u)
      exact ⟨i,by omega,l⟩
    exact ⟨n+1,by omega,by grind⟩

theorem two (q : Two (T₀ n)) : ∃ i j, i<j ∧ j≤n ∧ T₀ i 0<0 ∧ 0<T₀ j 0 := by
  induction n with
  | zero => obtain ⟨_,x,_,_,_,j⟩ := q;have := t₀.start x;grind
  | succ n ih =>
    by_cases u : T₀ (n+1) 0≤0
    · obtain ⟨i,j,a,b,l⟩ := ih ((t₀.link n).two hc q u)
      exact ⟨i,j,a,by omega,l⟩
    have z : Last (T₀ (n+1)) := by
      obtain ⟨x,y,i,j,_,k⟩ := q; exact ⟨y,lt_trans i j,k⟩
    obtain ⟨i,a,l⟩ := t₀.last hc ((t₀.link n).last hc z (by grind))
    exact ⟨i,n+1,by omega,by omega,l,by grind⟩

theorem three (q : Three (T₀ n)) :
    ∃ i j k, i<j ∧ j<k ∧ k≤n ∧ T₀ i 0<0 ∧ 0<T₀ j 0 ∧ T₀ k 0<0 := by
  induction n with
  | zero => obtain ⟨x,_,_,_,_,_,j,_⟩ := q;have := t₀.start x;grind
  | succ n ih =>
    by_cases u : 0≤T₀ (n+1) 0
    · obtain ⟨i,j,k,a,b,c,l⟩ := ih ((t₀.link n).three hc q u)
      exact ⟨i,j,k,a,b,by omega,l⟩
    have z : Two (T₀ (n+1)) := by
      obtain ⟨x,y,z,i,j,k,_,l,t⟩ := q; exact ⟨y,z,lt_trans i j,k,l,t⟩
    obtain ⟨i,j,a,b,l⟩ := t₀.two hc ((t₀.link n).two hc z (by grind))
    exact ⟨i,j,n+1,a,by omega,by omega,l.1,l.2,by grind⟩
end Tower
#print axioms Tower.three
end Reflect
