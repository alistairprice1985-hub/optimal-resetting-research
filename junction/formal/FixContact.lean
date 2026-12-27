import FixBalance
import FixChain
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge Moments
namespace Optical.Taper
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [Euclidean R]
variable {r s t x y z a b c d e h u v w A B C D E H K L M X Y Z δ α β γ : R}
variable {j i n m k N : Nat} {f g q F G : R → R} {S : R → Prop} {p l τ U V : Nat → R}
variable {Ω : (Nat → R) → Prop} {φ ψ : (Nat → R) → R → R} {W : (Nat → R) → R}
open Brouwer (Scalar ContinuousOn Supported Near)

namespace Contact

theorem budget (small : 48*e*(8:R)^n≤z) (nn : 0≤e) : 16*e≤z ∧ e≤z := by
  have b : 1≤(8:R)^n := by
    clear small
    induction n with
    | zero => rw [Semiring.pow_zero]; exact le_refl _
    | succ n ih => rw [Semiring.pow_succ]; grind
  have := mul_le_mul_of_nonneg_left b nn; grind

/-- Compare the ideal excess H with the perturbation after compensation,
both divided by the positive transfer prefactor. The lower bound on the
ideal excess is required pointwise, with equality to zero at the nodes.
Only a one-sided perturbation estimate is needed off the central disk. -/
theorem preserve (hn : 2≤n) (nodes : Nodes S δ τ n) (h : Pairs τ n)
    (zp : 0<z) (small : 48*e*(8:R)^n≤z)
    (s : ∀ x, 4*norm x≤1 → S x)
    (ideal : z*chain τ n y≤8*H) (zero : chain τ n y=0 → H=0)
    (comp : norm u≤2*e)
    (inside : S y → ∃ r, norm r≤e ∧ t+u=chain τ n y*r)
    (outside : ¬S y → -e≤t) :
    z*chain τ n y≤16*(H+t+u) ∧ 0≤H+t+u ∧
      (H+t+u=0 ↔ ∃ i, i<n ∧ y=τ i) := by
  have nn : 0≤e := by have := normNN u; grind
  obtain ⟨a,b⟩ := sign h y
  have q : -(z*chain τ n y)≤16*(t+u) ∧ (chain τ n y=0 → t+u=0) := by
    by_cases j : S y
    · obtain ⟨r,l,w⟩ := inside j
      have p : -z≤16*r := by have := normSides r; have := (budget small nn).1; grind
      have := mul_le_mul_of_nonneg_right p a
      rw [w]; constructor
      · grind
      intro d; rw [d,Semiring.zero_mul]
    have r : 1≤4*norm y := by
      by_cases c : 4*norm y≤1
      · exact False.elim (j (s y c))
      grind
    have d := lower nodes h hn r
    have f := mul_le_mul_of_nonneg_right small a
    have g := mul_le_mul_of_nonneg_left d nn
    have := normSides u; have := outside j
    refine ⟨by grind,?_⟩
    intro k; rw [k,Semiring.mul_zero] at d; grind
  have v : z*chain τ n y≤16*(H+t+u) := by grind
  have w := mul_nonneg (le_of_lt zp) a
  refine ⟨v,by grind,?_⟩
  rw [←b]
  constructor
  · intro u
    exact le_antisymm ((mul_le_mul_iff_of_pos_left zp).mp (by grind)) a
  intro j; rw [zero j]; have := q.2 j; grind

variable {T : R → Prop}

/-- Quantitative survival of precisely the prescribed contacts on T.
The parameter is the same one that supplies the Newton cancellation. -/
theorem exactList (hc : CompleteUnit R) (hn : 2≤n)
    (s : ∀ x, 4*norm x≤1 → S x) (nodes : Nodes S δ τ n) (pair : Pairs τ n)
    (zp : 0<z) (base : Deck (2*n) (32*z) p) (small : 48*e*(8:R)^n≤z)
    (ct : Pointwise (2*n) (Deck (2*n) (64*z)) S φ)
    (bk : ∀ U, Deck (2*n) (64*z) U → Book S δ (n+1) (φ U) e)
    (tail : ∀ U, Deck (2*n) (64*z) U → ∀ y, T y → ¬S y → -e≤φ U y)
    (range : ∀ y, T y → norm y≤1)
    (ideal : ∀ y, T y → z*chain τ n y≤8*(f y-read p (2*n) y))
    (zero : ∀ y, T y → chain τ n y=0 → f y=read p (2*n) y) :
    ∃ U, Deck (2*n) (64*z) U ∧ cost (fun i => U i+p i) (2*n)≤2*e ∧
      ∀ y, T y → z*chain τ n y≤16*(f y+φ U y+read U (2*n) y) ∧
        0≤f y+φ U y+read U (2*n) y ∧
        (f y+φ U y+read U (2*n) y=0 ↔ ∃ i, i<n ∧ y=τ i) := by
  have d : Deck (2*n) (64*z) p := ⟨base.1,base.2.loose (by grind)⟩
  obtain ⟨U,u,_,c,w,ρ,b,q⟩ := balance hc hn s nodes zp base
    (budget small (bk p d).nn).2 ct bk
  refine ⟨U,u,c,?_⟩
  intro y l
  have g := preserve hn nodes pair zp small s (ideal y l)
    (fun r => by rw [zero y l r]; grind (ematch := 0)) (w y (range y l))
    (fun a => ⟨ρ y,b.val a,q y a⟩) (tail U u y l)
  rw [readAdd,
    show f y-read p (2*n) y+φ U y+(read U (2*n) y+read p (2*n) y)=
      f y+φ U y+read U (2*n) y by grind (ematch := 0)] at g
  exact g

#print axioms exactList
end Contact
end Optical.Taper
