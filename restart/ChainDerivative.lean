import ChainExtrema
open Std Lean.Grind Lean.Grind.OrderedRing Upper Degree FirstStep
open Lean.Grind.Field.IsOrdered Transient Permutations Critical
namespace FiniteChain
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {f u g v : R → R} {n d : Nat} {P : R → Prop}

theorem swapW (sel : Zeros (W u v f g) P n) : Zeros (W f g u v) P n := by
  induction sel with
  | nil => exact Zeros.nil _
  | @next _ x k _ low m _ ih =>
    obtain ⟨l,h,el,eh,ne,q⟩ := m
    apply Zeros.next low _ ih
    refine ⟨l,_,el,(Expr.const (-1)).mul eh,ne,?_⟩
    intro y
    have e := q y
    unfold Critical.W at *
    grind

theorem reciprocal (hc : CompleteUnit R)
    (hf : Minimal.Series (d+1) f) (hu : Form true (d+1) u)
    (pf : ∀ x, 0 ≤ x → 0 < f x)
    (nc : ∃ x, 0 < x ∧ u x/f x ≠ u 0/f 0) :
    ∃ D : R → R, (∀ x, 0 ≤ x → HasDerivative (fun y => u y/f y) x (D x)) ∧
      ∀ n, Zeros D (Nonneg R) n → n+1 ≤ d := by
  have ef := (Form.general hf).expr
  obtain ⟨g,_,df⟩ := ef.diff
  obtain ⟨v,_,du⟩ := hu.expr.diff
  have nn : ∃ x, 0 < x ∧ f x/u x ≠ f 0/u 0 := by
    obtain ⟨x,p,h⟩ := nc
    have a := pf x (by grind)
    have b := pf 0 (by grind)
    have c := (hu.sign x (by grind)).2 (by omega)
    have e := (hu.sign 0 (by grind)).2 (by omega)
    refine ⟨x,p,?_⟩
    intro bad
    apply h
    have hc := denom (x:=f x) c
    have he := denom (x:=f 0) e
    have ha := denom (x:=u x) a
    have hb := denom (x:=u 0) b
    have t : f x*u 0 = u x*f 0 := by rw [bad] at hc; grind
    have s : (u x/f x-u 0/f 0)*(f x*f 0) = 0 := by
      calc
        _ = (u x/f x*f x)*f 0-(u 0/f 0*f 0)*f x := by grind
        _ = _ := by rw [ha,hb]; grind
    have := mul_pos a b
    have := Minimal.cancel (show f x*f 0 ≠ 0 by grind) (b:=u x/f x-u 0/f 0) (by grind)
    grind
  refine ⟨fun x => W u v f g x / (f x*f x),fun x hx => slope du df x (pf x hx),?_⟩
  intro n sel
  apply criticalPoints hc hf hu df du nn
  apply swapW
  apply numeratorZeros (ef.mul ef) _ sel (fun _ h => h)
  intro x hx
  have := mul_pos (pf x hx) (pf x hx)
  grind

variable {H : Mat R} {xs : List Nat} {p : Nat → R → R} {t r : R}

theorem Physical.positiveA (ok : Physical H xs p t) (nd : xs.Nodup)
    (norm : normalized p xs) (hr : 0 ≤ r) : 0 < A H xs (terms R xs) p t r := by
  have eq := cleared H xs nd _ (signed R xs nd) (validTerms R xs nd) p t r _
    (ok.sol nd norm hr)
  have pos := ((ok.denominator nd norm).sign r hr).2 (lengthPositive norm)
  apply (mul_lt_mul_iff_of_pos_left (ok.uniqueMean nd norm hr).1).mp
  grind

/-- Derivative of the mean itself, with orders of vanishing. -/
theorem critical (hc : CompleteUnit R) (H : Mat R) (hH : ∀ i j, Good (H i j))
    (xs : List Nat) (nd : xs.Nodup)
    (p : Nat → R → R) (hp : ∀ i, Good (p i)) (norm : normalized p xs)
    (t : R) (ok : Physical H xs p t)
    (nc : ∃ x, 0 < x ∧ mean H xs p t x ≠ mean H xs p t 0) :
    ∃ D : R → R, (∀ x, 0 ≤ x → HasDerivative (mean H xs p t) x (D x)) ∧
      ∀ n, Zeros D (Nonneg R) n → n+2 ≤ xs.length := by
  have pos := lengthPositive norm
  have f := Minimal.freeze (degree H hH xs nd _ (validTerms R xs nd) p hp norm).2 t
  have u := ok.denominator nd norm
  have e : xs.length = (xs.length-1)+1 := by omega
  rw [e] at f u
  obtain ⟨D,s,c⟩ := reciprocal hc f u (fun _ hr => ok.positiveA nd norm hr) nc
  refine ⟨D,s,?_⟩
  intro n sel
  have := c n sel
  omega

#print axioms critical
end FiniteChain
