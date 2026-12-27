import WitnessEnvelope
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof
open Bridge
namespace Witness
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

variable {N i j : Nat} {L M X Y E W α β : R}

section
variable [Euclidean R] {S U P m g : Table R} {f : Map R} {h : Nat} {H0 : R}

structure Origin (m g : Table R) (f : Map R) (K Z a A : R) (n h : Nat) : Prop where
  data : ∃ E L X : R, ∃ p : Nat,
    Growth f Z a A E L n (order h p) p ∧ 32000*a^2=1 ∧
    (∀ x, 0<x → f (real x)=real (-(normalized K m 1 x))) ∧
    Moments.Ladder m (order h p+2) ∧ Moments.Ladder g (order h p) ∧
    UpperAt (normalized K m 0 (a^2)) (a^2) ∧ 128*(4*(a^2)^2*E)≤1 ∧
    Probe (normalized K g) (order h p) (a^2) X ∧ X ≤ 2^h

structure SideData (K α β : R) (S m U P : Table R) (s B X H0 : R) (N : Nat) : Prop where
  arm : ArmAt P s
  attach : Multiplier U s N
  path : Segment (segment K S) s
  interval : Background (rest K α β S m U P) s B N
  background : rest K α β S m U P 0 s+α=1
  sigma : 1024000*s=1
  alpha : 0<α ∧ α≤1
  beta : 0<β
  Bmin : 65536≤B
  Hmin : 6*B≤(4*s)^2*H0
  sample : Probe P N s X
  derivatives : Moments.Ladder S (N+2) ∧ Moments.Ladder m (N+3) ∧
    Moments.Ladder U (N+3) ∧ Moments.Ladder P (N+3)

structure Remote (m S : Table R) (f : Map R) (K Z a A : R) (n h : Nat) : Prop where
  path : Moments.Ladder S n ∧ ∀ x, 0<x → 1≤S 0 x
  data : ∃ (E L X H0 B α β : R) (p : Nat) (U P : Table R),
    Growth f Z a A E L n (order h p) p ∧ 2*E≤1 ∧
    SideData K α β S m U P (a^2) B X H0 (order h p) ∧
    X≤2^h ∧ B≤2^p ∧ 0≤H0 ∧ 1+H0≤2^p ∧
    ∀ x, 0<x → f (real x)=real (signal K β S m 0 x)

theorem SideData.aux (w : SideData K α β S m U P s B X H0 N) :
    Auxiliary K α β S m U P s B X H0 N :=
  ⟨w.arm,w.attach,w.path,w.interval.wide,w.background,w.sigma,w.alpha,w.beta,
    w.Bmin,w.Hmin,w.sample,w.derivatives⟩

theorem Origin.direct (w : Origin m g f K Z a A n h) (ha : 12800≤A) :
    Direct m g f K Z a A n h := by
  obtain ⟨E,L,X,p,v,t⟩ := w.data
  exact ⟨E,L^380,X,380,p,v.envelope ha,t⟩

theorem Remote.indirect (d : Remote m S f K Z a A n h) (ha : 12800≤A) :
    Indirect m S f K Z a A n h := by
  obtain ⟨E,L,X,H0,B,α,β,k,U,P,v,t,w,r⟩ := d.data
  exact ⟨d.path,E,L^380,X,H0,B,α,β,380,k,U,P,v.envelope ha,t,w.aux,r⟩
end

variable {m g : Table R} {u ν : Nat → R} {φ : R → R}

def LongData [Euclidean R] (m : Table R) (n : Nat) (K Z A D : R) :=
  ∃ (a b c L : R) (g : Table R) (f : Map R) (h : Nat),
    (h:R) ≤ A*D ∧ PhysicalLow m g n b K c L ∧
      (Origin m g f K Z a A n h ∨ ∃ S, Remote m S f K Z a A n h)

theorem LongData.slow [Euclidean R] (q : LongData m n K Z A D) (ha : 12800≤A) :
    Slow m n K Z A D := by
  obtain ⟨a,b,c,L,g,f,h,d,p,e⟩ := q
  refine ⟨a,b,c,L,g,f,h,d,p,?_⟩
  rcases e with t|⟨S,t⟩
  · exact Or.inl (t.direct ha)
  exact Or.inr ⟨S,t.indirect ha⟩

def TransferAt [Euclidean R] (m : Table R) (n : Nat) (r K Z A D : R) :=
  ∃ q, Reference q (Z^2) (m 0 r) ∧ Raw q (Z^2) n ∧
    (∀ b, 0 < b → mean q (real (K*b))=real (m 0 b)) ∧
    (Blocks q A D ∨ LongData m n K Z A D)

/-- The lower complex witness is now proved in both slow cases.
    No lower bound for the detector or for an analytic supremum
    occurs among the assumptions. -/
theorem certified (hc : CompleteUnit R) (hk : 1 ≤ K) (ha : 12800 ≤ A) (hd : 1 ≤ D)
    (s : SpectrumData K ν φ) (path : ∀ r, 0 < r → RealData m r (φ r))
    (d : Moments.Ladder m (n+1)) (roots : Moments.Roots (Moments.Stationary m) n b u)
    (input : ∀ [Euclidean R], ∀ r Z, 0 < r → 1 ≤ K*r → r ≤ 384 → 2*φ r = 3 →
      Z^2 = K*r → 1 ≤ Z → TransferAt m n r K Z A D) :
    (n:R)^4 ≤ 1000000000000000*A^12*K*D^2 := by
  apply Witness.full hc hk ha hd s path d roots
  intro _ r Z p l h e q z
  obtain ⟨u,v,w,t,g⟩ := input r Z p l h e q z
  refine ⟨u,v,w,t,?_⟩
  rcases g with b|b
  · exact Or.inl b
  exact Or.inr (b.slow ha)

#print axioms certified

end Witness
