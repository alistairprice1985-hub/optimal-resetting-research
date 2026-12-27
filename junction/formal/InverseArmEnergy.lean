import InverseArmIntegral
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper Short
namespace InverseArm
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {n K r s a b t z x u v w I L : R} {f g q : R → R} {Z : R → Jet R}
variable {l : Integral R n} {β : R → R}

def inertia (Z : R → Jet R) (r : R) := (Z r).v-r*(Z r).d

namespace Integral
variable (p : Integral R n)

def mass (g : R → R) := p.A 0 n (fun x => g x*g x)
def potential (β q : R → R) := p.A 0 n (fun x => β x*(q x*q x))
noncomputable def linearTent (β : R → R) (z : R) := p.A 0 n (fun x => β x*tent z x)
noncomputable def load (β q : R → R) (z : R) := p.A 0 n (fun x => β x*(q x*tent z x))
noncomputable def weight (β : R → R) (z : R) := p.A 0 n (fun x => β x*(tent z x*tent z x))
end Integral

/-- Input at a single test rate. Spatial identities use the cumulative mass
coordinate x, the flux q and g = −q'. No rate derivatives enter the data. -/
structure Data (l : Integral R n) (β g q : R → R) (Z : R → Jet R) (K r : R) : Prop where
  length : 0 < n
  cap : 0 < K
  rate : 0 ≤ r
  density : l.ok β
  sol : l.ok g
  flux : l.ok q
  lower : ∀ x, Within n x → 1 ≤ K*β x
  gn : ∀ x, Within n x → 0 ≤ g x
  qn : ∀ x, Within n x → 0 ≤ q x
  tip : q n=0
  cumulative : ∀ x, Within n x → q x = 1-l.A 0 x g
  squareFlux : ∀ x, Within n x → q x^2=2*l.A x n (fun y => g y*q y)
  squareSol : ∀ x, Within n x → g x^2-g n^2=2*r*l.A x n (fun y => β y*(g y*q y))
  energy : (Z r).v=l.mass g+r*l.potential β q
  major : ∀ s, 0 ≤ s → (Z s).v ≤ l.mass g+s*l.potential β q
  test : ∀ z, 0 < z → 2*z ≤ n → ∀ t s, 0 ≤ s →
    (Z s).v ≤ l.mass g+s*l.potential β q+2*t*(s-r)*l.load β q z+t^2*(2*z+s*l.weight β z)

namespace Data
variable (h : Data l β g q Z K r)
include h

theorem beta (i : Within n x) : 0 ≤ β x := by
  apply (mul_le_mul_iff_of_pos_left h.cap).mp
  have := h.lower x i; grind

theorem first (c : Curve Z) (rp : 0 < r) : (Z r).d=l.potential β q := by
  have a := ((D.const (l.mass g)).add (D.id.mul (D.const (l.potential β q)))).sub c.diff
  have w := (a.well (x:=r) ⟨h.rate,1,zero_lt_one,by
    intro y yp _ _
    have := h.major y yp; have := h.energy; grind⟩).2 rp
  grind

theorem exactI (c : Curve Z) : inertia Z r=l.mass g := by
  rw [inertia,h.energy]
  by_cases p : 0 < r
  · rw [h.first c p]; grind
  have := h.rate
  rw [show r=0 by grind]; grind

theorem norm : l.A 0 n g=1 := by
  have := h.cumulative n ⟨le_of_lt h.length,le_refl _⟩
  have := h.tip
  grind

theorem positive : 1 ≤ n*l.mass g := by
  have t := l.cauchy h.sol (l.mul _ _ h.sol h.sol) h.length (le_refl _)
  rw [h.norm] at t
  unfold Integral.mass; grind

theorem mp : 0 < l.mass g := by
  apply (mul_lt_mul_iff_of_pos_left h.length).mp
  have := h.positive; grind

theorem start : q 0=1 := by
  have u := l.piece 0 0 n _ (le_refl _) (le_refl _) (le_of_lt h.length) (le_refl _) h.sol
  have := h.cumulative 0 ⟨le_refl _,le_of_lt h.length⟩
  grind

theorem energyComparison (i : Within n x) : r*(q x)^2 ≤ K*(g x)^2 := by
  have t := l.mul _ _ h.sol h.flux
  have s := l.mul _ _ h.density t
  have v := l.mono x n _ _ i.1 i.2 (le_refl _) t (l.mul _ _ (l.constant K) s)
    (by
      intro y yl yu
      have j : Within n y := ⟨le_trans i.1 yl,yu⟩
      have := mul_le_mul_of_nonneg_right (h.lower y j) (mul_nonneg (h.gn y j) (h.qn y j))
      grind)
  rw [l.scale _ _ _ _ i.1 i.2 (le_refl _) s] at v
  have := mul_le_mul_of_nonneg_left v h.rate
  have := congrArg (K * ·) (h.squareSol x i)
  have := mul_nonneg (le_of_lt h.cap) (sq_nonneg (a:=g n))
  rw [h.squareFlux x i]
  grind

theorem geometric (wp : 0 ≤ w) (wb : K*w^2 ≤ r) : w ≤ 2*l.mass g := by
  have j := le_of_lt h.length
  have t := l.mul _ _ h.sol h.flux
  have b := l.mono 0 n _ _ (le_refl _) j (le_refl _) (l.mul _ _ (l.constant w) t)
    (l.mul _ _ h.sol h.sol) (by
      intro x xl xu
      have i : Within n x := ⟨xl,xu⟩
      have z := mul_le_mul_of_nonneg_right wb (sq_nonneg (a:=q x))
      have e := h.energyComparison i
      have p := h.gn x i
      have l1 : w*q x ≤ g x := by
        by_cases a : g x < w*q x
        · have := mul_pos h.cap (mul_pos (show 0 < w*q x-g x by grind) (show 0 < w*q x+g x by grind))
          grind
        grind
      have := mul_le_mul_of_nonneg_left l1 p; grind)
  rw [l.scale _ _ _ _ (le_refl _) j (le_refl _) t] at b
  have := congrArg (w * ·) (h.squareFlux 0 ⟨le_refl _,j⟩)
  rw [h.start] at this
  unfold Integral.mass
  grind

theorem rateBound : r ≤ 4*K*(l.mass g)^2 := by
  let a := 2*l.mass g
  by_cases y : K*a^2 < r
  · obtain ⟨d,p,u⟩ := keepsign (show 0 < r-K*a^2 by grind) (le_refl _) zero_le_one
      ((Bdd.const (-K)).mul ((Bdd.const (2*a)).add Bdd.rate))
    obtain ⟨z,zp,j,_⟩ := smaller p p
    have := u z (by grind) j
    have := h.mp
    have := h.geometric (w:=a+z) (by unfold a; grind) (by grind)
    unfold a at *; grind
  unfold a at *; grind

#print axioms rateBound
end Data
end InverseArm
