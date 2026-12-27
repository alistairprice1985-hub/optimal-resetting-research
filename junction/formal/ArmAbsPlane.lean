import ArmAbsData
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Short.Taylor Moments
namespace ArmAbs
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v w A B C H K L M N P Q S T V W X Y Z δ α β γ ε ρ σ p q : R}
variable {E f g : R → R} {j k i n : Nat} {F G U V₀ : Nat → R} {m : Nat → R → R}

open Tower
def jump (a:R) (F:Nat → R) (i:Nat) := F (i+1)-a*F i
def walk : List R → (Nat → R) → Nat → R
  | [],F=>F
  | a::l,F=>walk l (jump a F)

def pulse (x:R) (k n:Nat) :=
  if k≤n then fac n * (x^(n-k)*(fac (n-k))⁻¹) else 0

theorem clean (x:R) (n:Nat) : pulse x 0 n=x^n := by
  rw [pulse,if_pos (Nat.zero_le _),Nat.sub_zero]
  have := Field.mul_inv_cancel (show (fac n:R)≠0 by have := Tower.pos (R:=R) n;grind)
  grind

theorem step (x:R) (n k:Nat) : pulse x (k+1) (n+1)=((n+1:Nat):R)*pulse x k n := by
  unfold pulse
  simp only [Nat.succ_le_succ_iff,Nat.succ_sub_succ_eq_sub,fac]
  split <;> grind

theorem trim (x:R) (n k:Nat) :
    x*pulse x (k+1) n + ((k+1:Nat):R)*pulse x k n=pulse x (k+1) (n+1) := by
  rw [step]
  by_cases u : k+1≤n
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le u
    unfold pulse
    rw [if_pos (by omega),if_pos (by omega),
      show k+1+j-(k+1)=j by omega,show k+1+j-k=j+1 by omega,
      Semiring.pow_succ,show (fac (j+1):R)=((j+1:Nat):R)*fac j from rfl]
    have h := Field.mul_inv_cancel (show (fac j:R)≠0 by have := Tower.pos (R:=R) j;grind)
    have z := Field.mul_inv_cancel (show ((j+1:Nat):R)*fac j≠0 by
      have := Tower.pos (R:=R) (j+1);rw [fac] at this;grind)
    have v : ((k+1+j+1:Nat):R)=((k+1:Nat):R)+((j+1:Nat):R) := by
      rw [←Semiring.natCast_add,show k+1+j+1=k+1+(j+1) by omega]
    have eq : ((j+1:Nat):R)*(((j+1:Nat):R)*fac j)⁻¹=(fac j)⁻¹ := by
      have := congrArg (fun p:R=>p*(fac j)⁻¹) z
      grind
    rw [v]
    grind
  by_cases e : n=k
  · subst n
    rw [pulse,if_neg (by omega)];grind
  unfold pulse
  rw [if_neg u,if_neg (by omega)];grind

theorem walkLin (l:List R) (x y:R) (i:Nat)
    (e : ∀ j, U j=x*F j+y*G j) :
    walk l U i=x*walk l F i+y*walk l G i := by
  induction l generalizing U F G with
  | nil => exact e i
  | cons a l ih =>
    simp only [walk]
    apply ih
    intro j
    rw [jump,e _,e _,jump,jump]
    grind

theorem walkPos (l:List R) (x a:R) (i k:Nat) :
    walk (a::l) (pulse x (k+1)) i =
    (x-a)*walk l (pulse x (k+1)) i+((k+1:Nat):R)*walk l (pulse x k) i := by
  rw [walk];apply walkLin
  intro j
  rw [jump,←trim]
  grind

theorem walkZero (l:List R) (x a:R) (i:Nat) :
    walk (a::l) (pulse x 0) i=(x-a)*walk l (pulse x 0) i := by
  have := walkLin (U:=jump a (pulse x 0)) (F:=pulse x 0) (G:=pulse x 0) l
    (x-a) 0 i (by intro j;rw [jump,clean,clean,Semiring.pow_succ];grind)
  rw [walk,this];grind
end ArmAbs
