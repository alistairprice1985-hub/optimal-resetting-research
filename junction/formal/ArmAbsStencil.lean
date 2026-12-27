import ArmAbsPadding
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

structure Stencil (L:(Nat → R) → R) (n:Nat) : Prop where
  lin : ∀ (u v : Nat → R) (x:R), L (fun j=>u j+x*v j)=L u+x*L v
  localEq : ∀ (u v : Nat → R), (∀ j,j≤n → u j=v j) → L u=L v
  last : ∀ (u:Nat → R), L (pad n u)=fac (2*n)*u 0

variable {D₀:(Nat → R) → R}

def part (U F:Nat → R) (k j:Nat) := partialSum (fun i=>U i*pad i F j) k
theorem parts (U F:Nat → R) (h:j<k) : part U F k j=conv U F j := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases t : k=j
    · subst k
      have v (m:Nat) (b : m≤j+1) : part U F m j=partialSum (fun i=>U i*F (j-i)) m := by
        induction m with
        | zero => rfl
        | succ m ih =>
          change part U F m j+U m*pad m F j=_
          rw [ih (by omega),pad,if_pos (by omega),show partialSum (fun i=>U i*F (j-i)) (m+1)=partialSum (fun i=>U i*F (j-i)) m+U m*F (j-m) from rfl]
      exact v _ (le_refl _)
    change part U F k j+U k*pad k F j=_
    rw [ih (by omega),pad,if_neg (by omega)];grind

theorem Stencil.convBound (s : Stencil D₀ n) (p:∀ i,0≤U i) (q:∀ i,0≤D₀ (pad i F)) :
    U n*(fac (2*n)*F 0)≤D₀ (conv U F) := by
  have u (j:Nat) : 0≤D₀ (part U F j) := by
    induction j with
    | zero =>
      have a := s.lin (fun _=>0) (fun _=>0) 1
      rw [show (fun _:Nat=>(0:R)+1*0)=(fun _=>0) by funext;grind] at a
      change 0≤D₀ (fun _=>0)
      grind
    | succ j ih =>
      change 0≤D₀ (fun i=>part U F j i+U j*pad j F i)
      rw [s.lin]
      have := mul_nonneg (p j) (q j)
      grind
  rw [s.localEq _ (part U F (n+1)) (fun j h=>(parts _ _ (show j<n+1 by omega)).symm)]
  change _≤D₀ (fun i=>part U F n i+U n*pad n F i)
  rw [s.lin,s.last]
  have := u n;grind

theorem Stencil.add (s:Stencil D₀ n) (u v : Nat → R) :
    D₀ (fun j=>u j+v j)=D₀ u+D₀ v := by
  simpa only [Semiring.one_mul] using s.lin u v 1

theorem Stencil.pos (s : Stencil D₀ n) (d:Data f)
    (k : ∀ i,0≤D₀ (pad i (den d.q d.p)) ∧ 0≤D₀ (pad i (up d.q d.p)) ∧
      0≤D₀ (pad i (down d.q d.p)) ∧ 0≤D₀ (pad i (diff d.q d.p))) : 0<D₀ d.a := by
  have a := s.convBound (U:=d.P) (F:=den d.q d.p) (fun i=>le_of_lt (d.pos i).1) (fun i=>(k i).1)
  have b := s.convBound (U:=d.H) (F:=up d.q d.p) (fun i=>(d.pos i).2.1) (fun i=>(k i).2.1)
  have c := s.convBound (U:=d.J) (F:=down d.q d.p) (fun i=>(d.pos i).2.2.1) (fun i=>(k i).2.2.1)
  have e := s.convBound (U:=d.W) (F:=diff d.q d.p) (fun i=>(d.pos i).2.2.2) (fun i=>(k i).2.2.2)
  have ch (x:R) : Clear.coeffs x 0=1 := by
    rw [Clear.coeffs,show 2*0=0 by omega,Semiring.pow_zero,fac,Field.inv_one];grind
  have sh (x:R) : odd x 0=x := by
    rw [odd,show 2*0=0 by omega,fac,fac,Semiring.natCast_succ,Semiring.natCast_zero,
      show (0+1:R)*1=1 by grind,Field.inv_one];grind
  have u := mul_pos (d.pos n).1 (mul_pos (Tower.pos (2*n))
    (show 0<den d.q d.p 0 by rw [den,ch,ch];grind))
  have v := mul_nonneg (d.pos n).2.1 (mul_nonneg (le_of_lt (Tower.pos (2*n)))
    (show 0≤up d.q d.p 0 by rw [up,sh,sh];have := d.lo;grind))
  have w := mul_nonneg (d.pos n).2.2.1 (mul_nonneg (le_of_lt (Tower.pos (2*n)))
    (show 0≤down d.q d.p 0 by rw [down,sh,sh];have := d.hi;grind))
  rw [diff,ch,ch] at e
  rw [funext d.numerator,s.add,s.add,s.add]
  grind
end ArmAbs
