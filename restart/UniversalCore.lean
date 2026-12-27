import Universal
open Std Lean.Grind Lean.Grind.OrderedRing Mixture
namespace Universal
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {d : Nat} {B C : R} {p q : R → R}

theorem constant (n : Nat) {x : R} (l : -B ≤ x) (u : x ≤ B) :
    Bound n B (fun _ => x) := by
  induction n with
  | zero => exact ⟨x,l,u,fun _ => rfl⟩
  | succ n ih => exact liftB ih

theorem times (h : Bound d B p) {x X : R} (l : -X ≤ x) (u : x ≤ X) :
    Bound d (X*B) (fun z => x*p z) := by
  induction d generalizing p with
  | zero =>
    obtain ⟨v,i,j,f⟩ := h
    obtain ⟨a,b⟩ := interval l u i j
    exact ⟨x*v,a,b,fun r => by dsimp; rw [f]⟩
  | succ d ih =>
    obtain ⟨v,q,i,j,g,f⟩ := h
    obtain ⟨a,b⟩ := interval l u i j
    exact ⟨x*v,_,a,b,ih g,fun r => by dsimp; rw [f]; grind⟩

def K : Nat → R → R
  | 0, _ => -1
  | d+1, z => z*((2:R)⁻¹*(K d z + -1))

theorem Kbound (n : Nat) : Bound n (1:R) (K n) := by
  induction n with
  | zero => exact ⟨-1,by grind,by grind,fun _ => rfl⟩
  | succ n ih =>
    have e := Field.inv_mul_cancel (show (2:R) ≠ 0 by grind)
    have h := plus ih (constant n (x:=(-1:R)) (B:=1) (by grind) (by grind))
    have j := times h (x:=(2:R)⁻¹) (X:=(2:R)⁻¹) (by grind) (by grind)
    exact shift (by grind) (mono j (by grind))

theorem kid (n : Nat) {r z : R} (hz : (2+r)*z=2) :
    (2-z)*K n z*(2+r)^n = -z*(2+r)^n-2*(1-z) := by
  induction n with
  | zero => rw [K,Semiring.pow_zero]; grind
  | succ n ih =>
    have e := Field.inv_mul_cancel (show (2:R) ≠ 0 by grind)
    have h : z*(2+r)*(2:R)⁻¹ = 1 := by grind
    rw [K,Semiring.pow_succ]
    have g : (2-z)*(z*((2:R)⁻¹*(K n z + -1)))*((2+r)^n*(2+r)) =
        (z*(2+r)*(2:R)⁻¹)*((2-z)*K n z*(2+r)^n-(2-z)*(2+r)^n) := by grind
    rw [g,h,ih]
    grind

theorem Norm.atMinus (hp : Norm d B p) : -B ≤ p (-1) ∧ p (-1) ≤ B := by
  induction d generalizing B p with
  | zero => obtain ⟨_,l,u,f⟩ := hp; rw [f]; exact ⟨l,u⟩
  | succ d ih =>
    obtain ⟨x,c,f,b,l,u,k,h⟩ := hp
    have := ih k
    rw [h]
    grind

theorem stepId {v z r H J x w : R} (hz : (2+r)*z=2)
    (ih : (2-z)*H*(2+r)^d = -v*z*(2+r)^d-2*(1-z)*w)
    (hk : (2-z)*J*(2+r)^(d+1) = -z*(2+r)^(d+1)-2*(1-z)) :
    (2-z)*((1-z)*H + z*v + x*J)*(2+r)^(d+1) =
    -(x+ -1*v)*z*(2+r)^(d+1)-2*(1-z)*(x+r*w) := by
  have eq : (2-z)*((1-z)*H + z*v + x*J)*(2+r)^(d+1) =
      (1-z)*(2+r)*((2-z)*H*(2+r)^d) + (2-z)*(z*v)*(2+r)^(d+1) +
      x*((2-z)*J*(2+r)^(d+1)) := by rw [Semiring.pow_succ]; grind
  rw [eq,ih,hk]
  rw [Semiring.pow_succ]
  have t := congrArg (fun y => y*((1-z)*w)) hz
  grind

theorem perturb (hp : Norm d B p) :
    ∃ H : R → R, Bound d ((2^(d+1)-1)*B) H ∧
      ∀ r z, (2+r)*z=2 → (2-z)*H z*(2+r)^d =
        -p (-1)*z*(2+r)^d - 2*(1-z)*p r := by
  induction d generalizing B p with
  | zero =>
    obtain ⟨x,l,u,h⟩ := hp
    refine ⟨fun _ => -x, ⟨-x,by grind,by grind,fun _ => rfl⟩,?_⟩
    intro r z hz; rw [h,h,Semiring.pow_zero]; grind
  | succ d ih =>
    obtain ⟨x,c,f,b,l,u,k,h⟩ := hp
    obtain ⟨H,g,j⟩ := ih k
    have pp := twoPow (R:=R) (d+1)
    have pc := mul_nonneg (show (0:R) ≤ 2^(d+1)-1 by grind) b
    have y := diffB pc g
    have w := shift b (constant d k.atMinus.1 k.atMinus.2)
    have v := times (Kbound (R:=R) (d+1)) (x:=x) (X:=B-c) (by grind) u
    refine ⟨_,mono (plus (plus y w) v) ?_,?_⟩
    · have := mul_le_mul_of_nonneg_left (show c ≤ B by grind)
        (show (0:R) ≤ 2^(d+1)-1 by grind)
      rw [Semiring.pow_succ (2:R) (d+1)]
      grind
    · intro r z hz
      rw [h,h]
      exact stepId hz (j r z hz) (kid (d+1) hz)

#print axioms perturb
end Universal
