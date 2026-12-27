import SemigroupContinuous
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Short.Vol Short.RI Short.Taylor Moments
namespace Stopped
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {L x y z t a b e h d A K : R} {n : Nat} {f g F U V : R → R}


namespace EdgeC
open Bern

private theorem average {u v : Nat → R} {c : R} (p : 0≤y) (q : y≤1)
    (l : ∀ i, i≤n → -(a+b*v i)≤u i-c ∧ u i-c≤a+b*v i) :
    -(a+b*B v n y)≤B u n y-c ∧ B u n y-c≤a+b*B v n y := by
  induction n generalizing u v with
  | zero => exact l 0 (by omega)
  | succ n ih =>
    have r := ih (u:=u) (v:=v) (fun i h => l i (by omega))
    have s := ih (u:=fun i => u (i+1)) (v:=fun i => v (i+1)) (fun i h => l _ (by omega))
    have w : 0≤1-y := by grind
    have := mul_le_mul_of_nonneg_left r.1 w
    have := mul_le_mul_of_nonneg_left r.2 w
    have := mul_le_mul_of_nonneg_left s.1 p
    have := mul_le_mul_of_nonneg_left s.2 p
    simp only [B]; grind

private def sample (f : R → R) (L : R) (n i : Nat) :=
  if i≤1 then f 0 else if n≤i then f L else f (point n L i)

private theorem meshError (hl : 0<L) (ha : 0<A) (hh : 0<h)
    (q : ∀ x y, Inside L x → Inside L y →
      -(h+A*(y-x)^2)≤f y-f x ∧ f y-f x≤h+A*(y-x)^2)
    (_hn : 2≤n) (i : Nat) (hi : i≤n+1) :
    -(h+A*(mesh n L)^2)≤sample f L n i-f (point n L i) ∧
      sample f L n i-f (point n L i)≤h+A*(mesh n L)^2 := by
  have p := point_range hl hi
  have v := mul_nonneg (le_of_lt ha) (sq_nonneg (a:=mesh n L))
  have a : point n L 0=0 := by unfold point; rw [Semiring.natCast_zero]; grind
  have b : point n L (n+1)=L := mesh_eq L n
  unfold sample
  split
  · by_cases t : i=0
    · rw [t,a]; grind
    have e := point_step L n 0
    have w := q _ 0 p ⟨le_refl _,le_of_lt hl⟩
    rw [show i=1 by omega] at w ⊢
    rw [a] at e
    rw [show point n L 1=mesh n L by grind] at w ⊢
    grind
  split
  · by_cases t : i=n+1
    · rw [t,b]; grind
    have w := q _ L p ⟨le_of_lt hl,le_refl _⟩
    have e := point_step L n n
    rw [b] at e
    rw [show i=n by omega] at w ⊢
    rw [e] at w
    exact w
  grind

private theorem chooseDegree (hc : CompleteUnit R) (hl : 0<L) (ha : 0<A) (hh : 0<h) :
    ∃ n : Nat, 2≤n ∧ A*(((n+1:Nat):R)*(mesh n L)^2)≤h := by
  obtain ⟨m,u,_⟩ := DiskProof.stepCount hc hh (mul_pos ha (power_pos hl 2))
  let n := m+2
  have r := mul_le_mul_of_nonneg_right (castLe (R:=R) (show m≤n+1 by unfold n;omega)) (le_of_lt hh)
  refine ⟨n,by unfold n; omega,?_⟩
  have z : ((n+1:Nat):R)*(A*(((n+1:Nat):R)*(mesh n L)^2)) = A*L^2 := by
    rw [show ((n+1:Nat):R)*(A*(((n+1:Nat):R)*(mesh n L)^2)) =
        A*(mesh n L*((n+1:Nat):R))^2 by grind,mesh_eq]
  by_cases c : h < A*(((n+1:Nat):R)*(mesh n L)^2)
  · have := mul_lt_mul_of_pos_left c (cast_pos n)
    grind
  grind

private theorem err (hl : 0<L) (ha : 0<A) (hh : 0<h)
    (q : ∀ x y, Inside L x → Inside L y →
      -(h+A*(y-x)^2)≤f y-f x ∧ f y-f x≤h+A*(y-x)^2)
    (hn : 2≤n) (small : A*(((n+1:Nat):R)*(mesh n L)^2)≤h) (hx : Inside L x) :
    -(4*h)≤B (sample f L n) (n+1) (L⁻¹*x)-f x ∧
      B (sample f L n) (n+1) (L⁻¹*x)-f x≤4*h := by
  obtain ⟨p,u⟩ := Bern.unit hl hx
  have v := average (v:=fun i => (mesh n L*(i:R)-x)^2) (n:=n+1)
    (u:=sample f L n) (a:=3*h) (b:=A) (c:=f x) p u (by
      intro i hi
      have l := meshError hl ha hh q hn i hi
      have r := q x _ hx (point_range hl hi)
      have j : (1:R)≤((n+1:Nat):R) := by
        have := cast_nn (R:=R) n
        rw [Semiring.natCast_succ]; grind
      have := mul_le_mul_of_nonneg_right j (mul_nonneg (le_of_lt ha) (sq_nonneg (a:=mesh n L)))
      unfold point at l r
      grind)
  rw [moment,mesh_eq,←Semiring.mul_assoc L,Field.mul_inv_cancel (by grind)] at v
  have y : L⁻¹*x*(1-L⁻¹*x)≤1 := by
    have := sq_nonneg (a:=L⁻¹*x); grind
  have := mul_le_mul_of_nonneg_left y
    (mul_nonneg (le_of_lt ha) (mul_nonneg (le_of_lt (cast_pos n)) (sq_nonneg (a:=mesh n L))))
  grind


/-- Polynomial approximation with fixed endpoint values and flat endpoint tangents. -/
theorem approximate (hc : CompleteUnit R) (hl : 0≤L) (p : EdgeC L f) (he : 0<e) :
    ∃ F U V, Pr L F U ∧ Pr L U V ∧ F 0=f 0 ∧ F L=f L ∧ U 0=0 ∧ U L=0 ∧
      ∀ x, Inside L x → -e≤F x-f x ∧ F x-f x≤e := by
  by_cases l : L=0
  · subst L
    refine ⟨_,_,_,Pr.const hc (f 0),Pr.const hc 0,rfl,rfl,rfl,rfl,?_⟩
    intro x hx
    obtain ⟨_,_⟩ := hx
    rw [show x=0 by grind]
    grind
  have hp : 0<L := by grind
  obtain ⟨h,hh,eh⟩ := splitTol he (show (0:R)<4 by grind)
  obtain ⟨A,ha,q⟩ := envelope hc hl p hh
  obtain ⟨n,hn,w⟩ := chooseDegree hc hp ha hh
  have t := (Bern.derivative hc L (Bern.diff (sample f L n)) n L⁻¹).scale hc (((n+1:Nat):R)*L⁻¹)
  refine ⟨_,_,_,Bern.derivative hc L (sample f L n) (n+1) L⁻¹,t,?_,?_,?_,?_,?_⟩
  · rw [show L⁻¹*0=0 by grind, atZero]
    simp [sample]
  · rw [Field.inv_mul_cancel l,atOne]
    unfold sample
    rw [if_neg (by omega),if_pos (by omega)]
  · unfold slope
    rw [show L⁻¹*0=0 by grind,atZero]
    rw [show Bern.diff (sample f L n) 0=f 0-f 0 by rfl]
    grind
  · unfold slope
    rw [Field.inv_mul_cancel l,atOne,show n+1-1=n by omega]
    have q₁ : sample f L n (n+1)=f L := by unfold sample; rw [if_neg (by omega),if_pos (by omega)]
    have q₂ : sample f L n n=f L := by unfold sample; rw [if_neg (by omega),if_pos (by omega)]
    rw [Bern.diff,q₁,q₂]
    grind
  intro x hx
  rw [←eh]
  exact err hp ha hh q hn w hx


end EdgeC
end Stopped
