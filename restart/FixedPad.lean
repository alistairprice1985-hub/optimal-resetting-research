import FixedLevel
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper Mixture Critical
namespace Fixed
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {d m n : Nat} {B C D a x y : R} {p q f g : R → R}
open FirstStep Transient Degree
variable {δ A r t : R}
variable {xs : List R} {z : Bool} {b h c : R}

def parity (R : Type) [Field R] (n : Nat) : R := if n%2=0 then 1 else -1

theorem parityEq (n : Nat) : parity R n = 1 ∨ parity R n = -1 := by
  unfold parity; split <;> grind

structure Shape (xs : List R) (z : Bool) (p : R → R) : Prop where
  nn : ∀ r, 0 ≤ r → 0 ≤ p (chart r)
  eq : ∀ r, 0 ≤ r → (p (chart r)=0 ↔ desired xs z r)

theorem shape (h : ∀ r ∈ xs, 0 ≤ r) (z : Bool) : Shape xs z (contact xs z) :=
  ⟨fun _ hr => contactPos _ _ (chartInfo hr).2.1,fun _ hr => contactZero h z hr⟩

theorem padded (h : ∀ r ∈ xs, 0 ≤ r) (k : 2*xs.length+z.toNat ≤ n+1) :
    ∃ p, Bound (n+1) (5*(3:R)^(n+1)) p ∧ Shape xs z p ∧ p 0=parity R (n+1) := by
  have eq : contact xs z 0=orient z := by rw [contact,root0]; grind
  by_cases same : orient (R:=R) z=parity R (n+1)
  · exact ⟨_,mono (contactBound h k) (by have := power3 (R:=R) (n+1); grind),
      shape h z,eq.trans same⟩
  have ne : 2*xs.length+z.toNat ≤ n := by
    have neq : 2*xs.length+z.toNat ≠ n+1 := by
      intro eq
      apply same
      rw [←eq]
      cases z with
      | false =>
        rw [parity,if_pos (by simp)]
        rfl
      | true =>
        rw [parity,if_neg (by simp)]
        rfl
    omega
  have c := contactBound h ne
  have p := Universal.times c (x:=(4:R)) (X:=4) (by grind) (le_refl _)
  let f := fun x => -contact xs z x+x*(4*contact xs z x)
  refine ⟨f,mono (Mixture.plus (liftB (negB c)) (shift (bpos p) p)) ?_,?_,?_⟩
  · rw [Semiring.pow_succ]; have := power3 (R:=R) n; grind
  · constructor
    · intro r hr
      have := mul_nonneg (show 0 ≤ 4*chart r-1 by have := chartInfo hr; grind) ((shape h z).nn r hr)
      unfold f; grind
    · intro r hr
      rw [←(shape h z).eq r hr]
      unfold f
      exact ⟨fun k => Minimal.cancel (a:=4*chart r-1) (by have := chartInfo hr; grind) (by grind),
        fun k => by rw [k]; grind⟩
  · have := parityEq (R:=R) (n+1)
    have : orient (R:=R) z=1 ∨ orient (R:=R) z = -1 := by cases z <;> simp [orient]
    unfold f; rw [eq]; grind

theorem cross (p : 0 < x) (q : 0 < y) (e : (a-b)*x=y*c) (l : 0 ≤ c) :
    b ≤ a ∧ (a=b ↔ c=0) := by
  have := mul_nonneg (le_of_lt q) l
  refine ⟨(mul_le_mul_iff_of_pos_right p).mp (by grind),?_,?_⟩
  · intro h; exact Minimal.cancel (show y ≠ 0 by grind) (by grind)
  · intro h; have := Minimal.cancel (show x ≠ 0 by grind) (b:=a-b) (by grind); grind

theorem scalarData (d : Nat) (bp : 0 < B) :
    ∃ c a : R, -1 ≤ a ∧ a ≤ 1 ∧ 1 ≤ 2*(1+2*c) ∧ (1+2*c)*a=c ∧
      ∀ p : R → R, Bound d (5*(3:R)^d) p → p 0=parity R d →
      ∃ y, 0 < y ∧ Bound d B (fun x => y*p x) ∧ y*p a= -c := by
  let M := 5*(3:R)^d
  let U := ((d:R)+1)*(((d:R)+1)*M)
  obtain ⟨k,kp,j,l⟩ := tiny2 (2*M) (4*(1+U)) bp (zero_lt_one (R:=R))
  have uu : 0 < U := by
    have := power3 (R:=R) d
    have q : 0 < (d:R)+1 := by have := natpos (R:=R) d; grind
    exact mul_pos q (mul_pos q (by unfold M; grind))
  have := mul_pos kp uu
  let c := -parity R d*k
  have par := parityEq (R:=R) d
  have z : -k ≤ c ∧ c ≤ k := by unfold c; rcases par with j|j <;> rw [j] <;> grind
  obtain ⟨p,inv,iu⟩ := node (show 1 ≤ 2*(1+2*c) by grind)
  let a := c*(1+2*c)⁻¹
  have e : (1+2*c)*a=c := by
    have := congrArg (· * c) (Field.mul_inv_cancel (show 1+2*c ≠ 0 by grind))
    unfold a; grind
  have al := Universal.interval z.1 z.2 (show -2 ≤ (1+2*c)⁻¹ by grind) iu
  have ra : -1 ≤ a ∧ a ≤ 1 := by unfold a; grind
  refine ⟨c,a,ra.1,ra.2,by grind,e,?_⟩
  intro f h m
  obtain ⟨g,b,q⟩ := linearDiv h (a:=0) (by grind) (by grind)
  have v := atUnit b ra.1 ra.2
  have w := Universal.interval al.1 al.2 v.1 v.2
  have z1 : -1 < 2*(f a-parity R d) ∧ 2*(f a-parity R d)<1 := by
    rw [q a,m]
    unfold a; unfold U M at l; grind
  have j1 : 1 < 2*(parity R d*f a) := by
    rcases par with j|j <;> rw [j] at z1 ⊢ <;> grind
  let D := parity R d*f a
  obtain ⟨dp,ip,ub⟩ := node (le_of_lt j1)
  have j2 := mul_le_mul_of_nonneg_left ub (le_of_lt kp)
  have vp := mul_pos kp ip
  refine ⟨_,vp,mono (Universal.times h (X:=2*k) (x:=k*D⁻¹) (by unfold D; grind) (by unfold D; grind))
      (by unfold M at j; grind),?_⟩
  have := congrArg (·*k) (Field.mul_inv_cancel (show parity R d*f a ≠ 0 by grind))
  unfold c
  grind

theorem fixed (s : Safe (n+1) δ) (ap : 0 < A) :
    ∃ m : R, 0 < m ∧ ∀ xs : List R, (∀ x ∈ xs, 0 ≤ x) → ∀ z : Bool,
      2*xs.length+z.toNat ≤ n+1 → Reach (n+1) δ A 0 m xs z := by
  obtain ⟨B,b,v⟩ := available s ap
  obtain ⟨c,a,lo,hi,t,e,j⟩ := scalarData (n+1) b
  refine ⟨1+c,by grind,?_⟩
  intro xs h z k
  obtain ⟨p,w,y,u⟩ := padded h k
  obtain ⟨g,gp,r,f⟩ := j p w u
  obtain ⟨l,q,m,eq⟩ := v _ a c 0 r lo hi t e f
  refine ⟨l,m,physical s l m.pos,?_⟩
  intro x hx
  obtain ⟨q1,q2⟩ := eq x hx
  rw [←y.eq x hx]
  exact cross q1 gp (by grind) (y.nn x hx)

#print axioms fixed
end Fixed
