import Mixture
open Std Lean.Grind Lean.Grind.OrderedRing Mixture
namespace Universal
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {d : Nat} {B C : R} {p q : R → R}

def eps (d : Nat) : R := ((16:R)^(max d 2))⁻¹
def rate (d : Nat) : R := 1+(-1:R)^(d+1)*eps d

def Norm : Nat → R → (R → R) → Prop
  | 0,B,p => ∃ x, -B ≤ x ∧ x ≤ B ∧ ∀ r, p r = x
  | n+1,B,p => ∃ x C q, 0 ≤ C ∧ -B+C ≤ x ∧ x ≤ B-C ∧ Norm n C q ∧ ∀ r, p r = x+r*q r

theorem Norm.nonneg (hp : Norm d B p) : 0 ≤ B := by
  cases d with
  | zero => obtain ⟨_,_,_,_⟩ := hp; grind
  | succ d => obtain ⟨_,_,_,_,_,_,_,_⟩ := hp; grind

theorem Norm.grow (hp : Norm d B p) (h : B ≤ C) : Norm d C p := by
  cases d with
  | zero =>
    obtain ⟨x,l,u,e⟩ := hp
    exact ⟨x,by grind,by grind,e⟩
  | succ d =>
    obtain ⟨x,c,f,b,l,u,k,e⟩ := hp
    exact ⟨x,c,f,b,by grind,by grind,k,e⟩

theorem Norm.add (hp : Norm d B p) (hq : Norm d C q) :
    Norm d (B+C) (fun r => p r + q r) := by
  induction d generalizing B C p q with
  | zero =>
    obtain ⟨x,l,u,e⟩ := hp
    obtain ⟨y,i,j,f⟩ := hq
    exact ⟨x+y,by grind,by grind,fun r => by dsimp; rw [e,f]⟩
  | succ d ih =>
    obtain ⟨x,c,f,b,l,u,k,e⟩ := hp
    obtain ⟨y,v,g,a,i,j,w,h⟩ := hq
    exact ⟨x+y,c+v,_,by grind,by grind,by grind,ih k w,fun r => by dsimp; rw [e,h]; grind⟩

theorem interval {x X y Y : R} (l : -X ≤ x) (h : x ≤ X) (a : -Y ≤ y) (b : y ≤ Y) :
    -(X*Y) ≤ x*y ∧ x*y ≤ X*Y := by
  have j := mul_le_mul_of_nonneg_right l (show 0 ≤ Y by grind)
  have k := mul_le_mul_of_nonneg_right h (show 0 ≤ Y by grind)
  by_cases s : 0 ≤ x
  · have := mul_le_mul_of_nonneg_left a s
    have := mul_le_mul_of_nonneg_left b s
    grind
  · have := mul_le_mul_of_nonpos_left a (show x ≤ 0 by grind)
    have := mul_le_mul_of_nonpos_left b (show x ≤ 0 by grind)
    grind

theorem Norm.scale (hp : Norm d B p) {x X : R} (l : -X ≤ x) (h : x ≤ X) :
    Norm d (X*B) (fun r => x*p r) := by
  induction d generalizing B p with
  | zero =>
    obtain ⟨y,i,j,f⟩ := hp
    obtain ⟨a,b⟩ := interval l h i j
    exact ⟨x*y,a,b,fun r => by dsimp; rw [f]⟩
  | succ d ih =>
    obtain ⟨y,v,g,a,i,j,w,f⟩ := hp
    have := interval l h (show -(B-v) ≤ y by grind) j
    exact ⟨x*y,X*v,_,mul_nonneg (by grind) a,by grind,by grind,ih w,
      fun r => by dsimp; rw [f]; grind⟩

theorem Norm.pad (hp : Norm d B p) : Norm (d+1) B p := by
  induction d generalizing B p with
  | zero =>
    obtain ⟨x,l,u,e⟩ := hp
    exact ⟨x,0,fun _ => 0,by grind,by grind,by grind,
      ⟨0,by grind,by grind,fun _ => rfl⟩,fun r => by rw [e]; grind⟩
  | succ d ih =>
    obtain ⟨x,c,f,b,l,u,k,e⟩ := hp
    exact ⟨x,c,f,b,l,u,ih k,e⟩

theorem Norm.shift (hp : Norm d B p) : Norm (d+1) B (fun r => r*p r) :=
  ⟨0,B,p,hp.nonneg,by grind,by grind,hp,fun _ => by grind⟩
end Universal
