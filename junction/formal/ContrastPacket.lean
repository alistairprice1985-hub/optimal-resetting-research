import ContrastIntegral
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Short.Taylor Moments
namespace Contrast
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v w A B C H K L M N P Q S T V W X Y Z δ α β γ ε ρ σ p q : R}
variable {E f g : R → R} {j k i n : Nat} {F G U V₀ : Nat → R} {m : Nat → R → R}
open YLow Short.RI Short.Vol Prism.JunctionLink
variable {w₀ w₁ w₂:R → R} {hc:CompleteUnit R} {M₀: R → Jet R}
open ArmAbs
variable {X₀ Y₀:Nat → R → R} {f₀ g₀:R → R}

def Pure (X:Nat → R → R) := Chain X ∧ ∀ i x,0≤x → 0≤X i x
def Absolute (f:R → R) := ∃ X,Pure X ∧ ∀ x,0<x → X 0 x=f x

theorem Pure.nn (p:Pure X₀) (i:Nat) (x:R) (l:0≤x) : 0≤X₀ i x := p.2 _ _ l
theorem Pure.prod (p:Pure X₀) (q:Pure Y₀) :
    Pure (fun i=>Leib X₀ Y₀ i 0 0) := by
  refine ⟨fun i=>Leib.chain p.1 q.1 i 0 0,?_⟩
  have u (i j k:Nat) (x:R) (l:0≤x) : 0≤Leib X₀ Y₀ i j k x := by
    induction i generalizing j k with
    | zero => exact mul_nonneg (p.2 _ _ l) (q.2 _ _ l)
    | succ i ih =>
      rw [Leib]
      have := ih (j+1) k;have := ih j (k+1);grind
  exact fun i x l=>u i 0 0 x l

theorem Absolute.mul (p:Absolute f) (q:Absolute g) : Absolute (fun x=>f x*g x) := by
  obtain ⟨X,i,j⟩ := p;obtain ⟨Y,k,b⟩ := q
  exact ⟨_,i.prod k,fun x l=>by change X 0 x*Y 0 x=f x*g x;rw [j x l,b x l]⟩
theorem Absolute.add (p:Absolute f) (q:Absolute g) : Absolute (fun x=>f x+g x) := by
  obtain ⟨X,i,j⟩ := p;obtain ⟨Y,k,b⟩ := q
  refine ⟨fun n x=>X n x+Y n x,⟨fun n=>(i.1 n).add (k.1 n),?_⟩,fun x l=>by change X 0 x+Y 0 x=f x+g x;rw [j x l,b x l]⟩
  intro n x l;have := i.nn n x l;have := k.nn n x l;grind

theorem constPure (l:0≤x) : Absolute (fun _:R=>x) := by
  let F := fun n:Nat=>fun _:R=>if n=0 then x else 0
  refine ⟨F,⟨?_,?_⟩,by intros;rfl⟩
  · intro i;unfold F;rw [if_neg (by omega:i+1≠0)]
    exact D.const _
  intro i z _;unfold F;split <;> grind

theorem idPure : Absolute (fun x:R=>x) := by
  obtain ⟨F,h,q⟩ := constPure (zero_le_one (R:=R))
  let M := fun i:Nat=>Nat.casesOn (motive:=fun _=>R → R) i (fun x:R=>x) F
  refine ⟨M,⟨?_,?_⟩,by intros;rfl⟩
  · intro i
    cases i with
    | zero =>
      apply D.id.eq
      intro x l
      exact (extendEq (h.1 0) (D.const 1) q l).symm
    | succ i => exact h.1 _
  intro i x l
  cases i with
  | zero => exact l
  | succ i => exact h.2 i _ l

theorem Absolute.repr (hc:CompleteUnit R) (v:Entire U) (r:Represents U f) : Absolute f := by
  obtain ⟨X,h⟩ := Variation.table hc v
  refine ⟨X,⟨fun i=>derive hc (Variation.entire v i) (h i) (h (i+1)),?_⟩,?_⟩
  · intro i x l;exact le_trans ((Variation.entire v i).nn 0) ((h i).low l)
  intro x l
  have e := le_of_lt l
  exact le_antisymm ((h 0 x e).2 _ (r _ e).1) ((r x e).2 _ (h 0 _ e).1)

structure Packet (K:R) (n:Nat) (f g:R → R) : Prop where
  kp : 1≤K
  abs : Absolute f
  bound : ∀ z,0<z → 0≤g z ∧ g z≤f (z^2) ∧ f (z^2)≤K^n*g (K*z)

theorem Packet.upper (p:Packet K n f g) : Packet K (n+1) f g := by
  refine ⟨p.kp,p.abs,?_⟩
  intro z h
  obtain ⟨l,v,b⟩ := p.bound z h
  have := mul_le_mul_of_nonneg_right p.kp (le_trans (le_trans l v) b)
  exact ⟨l,v,by rw [Semiring.pow_succ K n];grind⟩

theorem Packet.mul (p:Packet K i f f₀) (q:Packet K j g g₀) :
    Packet K (i+j) (fun x=>f x*g x) (fun z=>f₀ z*g₀ z) := by
  refine ⟨p.kp,p.abs.mul q.abs,?_⟩
  intro z l
  obtain ⟨a,b,c⟩ := p.bound z l;obtain ⟨d,e,h⟩ := q.bound z l
  have := YLow.product (le_trans a b) (le_trans d e) c h
  exact ⟨mul_nonneg a d,YLow.product a d b e,by rw [Semiring.pow_add];grind⟩

theorem Packet.add (p:Packet K i f f₀) (q:Packet K i g g₀) :
    Packet K i (fun x=>f x+g x) (fun z=>f₀ z+g₀ z) := by
  refine ⟨p.kp,p.abs.add q.abs,?_⟩
  intro z l
  obtain ⟨a,b,c⟩ := p.bound z l;obtain ⟨d,e,h⟩ := q.bound z l
  grind
theorem one (l:1≤K) : Packet K 0 (fun _:R=>1) (fun _=>1) :=
  ⟨l,constPure zero_le_one,fun z h=>by rw [Semiring.pow_zero];grind⟩
theorem rate (l:1≤K) : Packet K 0 (fun x=>x) (fun z=>z^2) := by
  refine ⟨l,idPure,?_⟩
  intro z h
  have := mul_le_mul_of_nonneg_right l (le_of_lt h)
  exact ⟨sq_nonneg,le_refl _,by rw [Semiring.pow_zero,Semiring.one_mul];exact Reflect.leSq (le_of_lt h) (by grind)⟩
end Contrast
