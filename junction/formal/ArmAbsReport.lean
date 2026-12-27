import ArmAbsClosed
import ArmAbsOne
import ArmAbsAlgebra
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Short.Taylor Moments
namespace ArmAbs
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v w A B C H K L M N P Q S T V W X Y Z δ α β γ ε ρ σ p q : R}
variable {E f g : R → R} {j k i n : Nat} {F G U V₀ : Nat → R} {m : Nat → R → R}
variable {X₀ Y₀ : Nat → R → R}
open Variation

theorem productRoots (s:Smooth X₀ Y₀) (w:Chain m)
    (a:∀ x,0<x → X₀ 0 x=m 0 x*Y₀ 0 x)
    (r:Ground (Stationary m) n t F) : Ground (osc X₀ Y₀) n t F := by
  refine ⟨r.range,r.mono,?_⟩
  intro i j l h e
  have p := (r.range i (by omega)).1
  have u (k:Nat) (b:1≤k) (c:k≤j-i+1) : m k (F i)=0 := by
    have := r.mono i (i+k-1) (by omega) (by omega)
    have := r.mono (i+k-1) j (by omega) h
    have v := r.vanish i (i+k-1) (by omega) (by omega) (by grind)
    rw [Stationary,show i+k-1-i+1=k by omega] at v
    exact v
  have d := Chain.prod (X₀:=X₀) (Y₀:=Y₀) s.num s.den w a p u
  have f := Chain.prod (X₀:=X₀) (Y₀:=Y₀) s.num s.den w a p
    (n:=j-i) (fun k b c=>u k b (by omega))
  have := s.pos (j-i+1) (F i) p
  rw [osc,d,f,Semiring.mul_assoc (m 0 (F i)),Field.mul_inv_cancel (by grind)]
  grind

def Report (m:Nat → R → R) (N:Nat) := ∀ {n:Nat} {t:R} {F:Nat → R},
    Ground (Stationary m) n t F → n≤N

def Closed (f:R → R) (N:Nat) := ∃ m:Nat → R → R, Chain m ∧ (∀ x,0≤x → m 0 x=f x) ∧ Report m N

theorem Data.patternClosed (hc:CompleteUnit R) (d:ArmAbs.Data f)
    (s:Smooth X₀ Y₀) (c:Chart d X₀ Y₀) (w:Chain m)
    (a:∀ x,0<x → X₀ 0 x=m 0 x*Y₀ 0 x)
    (r:Ground (Stationary m) n t F) : ∃ ℓ,Pattern d.inc 0 n 1 ℓ := by
  cases n with
  | zero => exact ⟨fun _=>0,by intros;omega,by intros;omega,by intros;omega⟩
  | succ n =>
    obtain ⟨j,p⟩ := c.stop hc
    obtain ⟨G,h⟩ := (productRoots s w a r).samples hc s
    obtain ⟨ℓ,e,u,v⟩ := extract hc s p (j:=j) (by omega) h
    exact ⟨ℓ,e,u,fun i a=>(c.sign _ _).mp (v i a)⟩

theorem Data.budget (hc:CompleteUnit R) (d:ArmAbs.Data f)
    (p:∀ {n:Nat} {t:R} {F:Nat → R},Ground (Stationary m) n t F → ∃ ℓ,Pattern d.inc 0 n 1 ℓ) :
    Report m 3 ∧ (d.p=d.q ∨ d.p= -d.q → Report m 1) := by
  constructor
  · intro n t F r
    obtain ⟨ℓ,_,l,u⟩ := p r
    by_cases a:n≤3
    · exact a
    have := u 0 (by omega);have := u 1 (by omega)
    have := u 2 (by omega);have := u 3 (by omega)
    exact False.elim (d.noFour hc _ _ _ _ (l 0 (by omega)) (l 1 (by omega)) (l 2 (by omega))
      (by grind) (by grind) (by grind) (by grind))
  intro v n t F r
  obtain ⟨ℓ,_,l,u⟩ := p r
  by_cases a:n≤1
  · exact a
  have := u 0 (by omega);have := u 1 (by omega)
  obtain ⟨i,_,_,h⟩ := fall (U:=d.inc) (l 0 (by omega))
    (mul_nonneg (sq_nonneg (a:=d.q)) (sq_nonneg (a:=d.q))) (by grind) (by grind)
  exact False.elim (not_lt_of_ge h (d.oneRise hc v i))

theorem Data.closed (hc:CompleteUnit R) (d:ArmAbs.Data (m 0)) (lad:∀ n,Ladder m n)
    (u:D f g) (e:∀ x,0<x → f x=m 0 x) :
    Closed f 3 ∧ (d.p=d.q ∨ d.p= -d.q → Closed f 1) := by
  obtain ⟨X,x⟩ := table hc d.ea
  obtain ⟨Y,y⟩ := table hc d.eb
  have c : Chart d X Y := ⟨x,y⟩
  have o := c.model hc lad (fun _ _=>rfl)
  obtain ⟨M,w,a⟩ := quotient o.smooth
  have b (x:R) (p:0≤x) : M 0 x=f x := by
    apply extendEq (w 0) u _ p
    intro t j
    rw [e t j]
    have h := o.smooth.pos 0 t (le_of_lt j)
    have := a t (le_of_lt j)
    have := o.base t j
    exact le_antisymm ((mul_le_mul_iff_of_pos_right h).mp (by grind))
      ((mul_le_mul_iff_of_pos_right h).mp (by grind))
  obtain ⟨l,r⟩ := d.budget (m:=M) hc
    (fun h=>d.patternClosed hc o.smooth c w (fun _ j=>a _ (le_of_lt j)) h)
  exact ⟨⟨M,w,b,l⟩,fun v=>⟨M,w,b,r v⟩⟩
#print axioms Data.closed
end ArmAbs
