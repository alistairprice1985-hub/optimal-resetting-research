import CountSplit
import CountGap
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper Moments
namespace Count
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {x y u : Nat → R} {a b c A B Z D K : R} {n k p : Nat}

variable {m g : Nat → R → R}

theorem scaleFourth (hi : (n:R)^2 ≤ 400000*(A^3)^2*Z*D) (hz : Z^2 ≤ 384*K) :
    (n:R)^4 ≤ 61440000000000*A^12*K*D^2 := by
  have nn := sq_nonneg (a:=(n:R))
  have sq := product nn nn hi hi
  have p : 0 ≤ A^12 := by have := sq_nonneg (a:=A^6); grind
  have k := mul_le_mul_of_nonneg_left hz (mul_nonneg p (sq_nonneg (a:=D)))
  grind

theorem combine (hk : 1 ≤ K) (ha : 1 ≤ A) (hd : 1 ≤ D) (hz : Z^2 ≤ 384*K)
    (lo : (k:R)^4 ≤ 663552*K) (hi : (n:R)^2 ≤ 400000*(A^3)^2*Z*D) :
    ((k+n:Nat):R)^4 ≤ 1000000000000000*A^12*K*D^2 := by
  have p : 1 ≤ A^12 := by
    have s := one ha ha
    have q := one s ha
    have v := one q q
    have := one v v
    grind
  have b := one p (one hd hd)
  have v := mul_le_mul_of_nonneg_right b (show 0 ≤ K by grind)
  have j := scaleFourth hi hz
  have z := cast_nn (R:=R) n
  have y := cast_nn (R:=R) k
  rw [Semiring.natCast_add]
  by_cases e : (k:R) ≤ (n:R)
  · have := fourth (show 0 ≤ (k:R)+(n:R) by grind)
      (show (k:R)+(n:R) ≤ 2*(n:R) by grind)
    grind
  have := fourth (show 0 ≤ (k:R)+(n:R) by grind)
    (show (k:R)+(n:R) ≤ 2*(k:R) by grind)
  grind

/-- Alternative analytic inputs. Gap uses the pole-cleared Jensen
    inequality and the cell data. A slow segment uses the transfer and
    survival inequalities, and the Jensen and Blaschke products. -/
def Analytic (m : Nat → R → R) (n : Nat) (b K Z A D : R) :=
  Gap n Z A D ∨
    ∃ (a h c L : R) (g : Nat → R → R),
      1 ≤ 1024*a ∧ a ≤ Z ∧ a^2 ≤ K*h ∧
      SmallRates m g n h K c L ∧ LargeRates m n b K a Z (A^3) D

/-- A selected finite list of positive zeros with multiplicity. b is
    the original rate cutoff, Z=√(K b), A is a common absolute bound
    for the constants in the analytic input, D is the length parameter. -/
theorem upper (hc : CompleteUnit R) (hk : 1 ≤ K) (hz : 1 ≤ Z)
    (scale : Z^2 ≤ 384*K) (endp : K*b ≤ Z^2)
    (ha : 1 ≤ A) (hd : 1 ≤ D)
    (der : Ladder m (n+1)) (r : Roots (Stationary m) n b x)
    (data : Analytic m n b K Z A D) :
    (n:R)^4 ≤ 1000000000000000*A^12*K*D^2 := by
  rcases data with gap|⟨a,h,c,L,g,pa,az,cut,lowRates,bands⟩
  · have e := combine (k:=0) hk ha hd scale
      (by rw [Semiring.natCast_zero]; grind) (gapBound hc hz ha hd gap)
    rw [Nat.zero_add] at e
    exact e
  have h3 : 1 ≤ A^3 := by have := one (one ha ha) ha; grind
  obtain ⟨i,j,nij,lo,hi⟩ := splitCount hc hk pa az h3 hd endp cut der lowRates bands r
  rw [nij]
  exact combine hk ha hd scale lo hi

#print axioms upper

end Count
