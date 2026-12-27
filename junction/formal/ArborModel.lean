import ArborProbe
import ArborBudget
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short.Vol Short.RI
namespace Arbor
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}
variable {N i j : Nat} {L M X Y E W α β : R}
variable {F G f g u h ρ : R → R}

open Bridge DiskProof Witness
variable {S U P m : Table R} {W : Tree R} {H0 : R}

structure Problem (W : Tree R) (c b d e s K : R) (m : Table R) : Prop where
  graph : Network c b d e W
  length : b+c=1
  cutoff : 32000*K*s=1
  mean : Physical c b d e W m
  localData : Local m K c s

theorem Problem.low (p : Problem W c b d e s K m) (hc : CompleteUnit R)
    (hk : 1≤K) (a : Family c b d e W) (n : Nat)
    (h : Mode d s W.back ∨ Mode e s W.side) :
    ∃ X, PhysicalLow m a.moment n s K c X := by
  have l : LowModel W c b d e s K m a.moment n := by
    refine ⟨p.length,p.cutoff,p.localData,a.renewal hc p.mean,a.ladder hc _,?_,h⟩
    intro t ht _
    obtain ⟨r,y⟩ := (a.series t ht).current (n+1)
    exact ⟨a.P t,a.Q t,r,y,fun _ _ => rfl⟩
  exact l.physical hc hk

variable [Euclidean R]

structure MainData (m : Table R) (F : Map R) (K Z a A : R) (n k : Nat) : Prop where
  data : ∃ E L : R, ∃ p : Nat,
    Growth F Z a A E L n (order (k+13) p) p ∧ 32000*a^2=1 ∧
    (∀ x, 0<x → F (real x)=real (-(normalized K m 1 x))) ∧
    Moments.Ladder m (order (k+13) p+2) ∧
    UpperAt (normalized K m 0 (a^2)) (a^2) ∧ 128*(4*(a^2)^2*E)≤1

structure Side (K α β : R) (S m U P : Table R) (s B e H0 : R)
    (ρ : R → R) (N : Nat) : Prop where
  arm : ArmAt P s
  attach : Multiplier U s N
  path : Witness.Segment (segment K S) s
  interval : Background (rest K α β S m U P) s B N
  background : rest K α β S m U P 0 s+α=1
  sigma : 1024000*s=1
  alpha : 0<α ∧ α≤1
  beta : 0<β
  Bmin : 65536≤B
  Hmin : 6*B≤(4*s)^2*H0
  value : SideValue e K ρ P
  derivatives : Moments.Ladder S (N+2) ∧ Moments.Ladder m (N+3) ∧
    Moments.Ladder U (N+3) ∧ Moments.Ladder P (N+3)

structure RemoteData (m S : Table R) (F : Map R) (K Z a A e : R)
    (ρ : R → R) (n k : Nat) : Prop where
  path : Moments.Ladder S n ∧ ∀ x, 0<x → 1≤S 0 x
  data : ∃ (E L H0 B α β : R) (p : Nat) (U P : Table R),
    Growth F Z a A E L n (order (k+13) p) p ∧ 2*E≤1 ∧
    Side K α β S m U P (a^2) B e H0 ρ (order (k+13) p) ∧
    B≤2^p ∧ 0≤H0 ∧ 1+H0≤2^p ∧
    ∀ x, 0<x → F (real x)=real (signal K β S m 0 x)

theorem Side.sample (p : Side K α β S m U P s B e H0 ρ N) (hc : CompleteUnit R)
    (hk : 1≤K) (h : Density e ρ) (hs : 0<s) (q : Peak e (K⁻¹*s) ρ X) :
    SideData K α β S m U P s B X H0 N :=
  ⟨p.arm,p.attach,p.path,p.interval,p.background,p.sigma,p.alpha,p.beta,p.Bmin,p.Hmin,
    sideProbe hc hs hk h q p.value (fun i l => p.derivatives.2.2.2 i (by omega)),p.derivatives⟩

#print axioms Problem.low

end Arbor
