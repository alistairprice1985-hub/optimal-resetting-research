import ContrastPair
import ContrastSqueeze
import ContrastEdge
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Short.Taylor Moments
namespace Contrast
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v w A B C H K L M N P Q S T V W X Y Z δ α β γ ε ρ σ p q : R}
variable {E f g : R → R} {j k i n : Nat} {F G U V₀ : Nat → R} {m : Nat → R → R}
open YLow Short.RI Short.Vol Prism.JunctionLink
variable {w₀ w₁ w₂:R → R} {hc:CompleteUnit R} {M₀: R → Jet R}
open Correct
variable {X₀ Y₀:Nat → R → R} {U₀ V₁:Nat → Nat → R → R}

open ArmAbs
variable {I J Z₀:Nat → R}
def joins (X:Nat → R → R) (A:Nat → Nat → R → R) : Bundle R :=
  fun k i=>match i with
  | none=>X k
  | some j=>A j k

def Ident (X:Nat → R → R) (f:R → R) := ArmAbs.Chain X ∧ ∀ r,0<r → X 0 r=f r

theorem strip (h:0<c) (q:a*c=b*c) : a=b := by
  apply le_antisymm <;> apply (mul_le_mul_iff_of_pos_right h).mp <;> grind

theorem continuous (hc:CompleteUnit R) (e:Switch.BM.Exponential E)
    {A₀:Nat → R → R} (q:∀i,Build E (U i) (I i) (J i) (F i) (G i) (A₀ i) (U₀ i) (V₁ i))
    (k:Lim U 1) (i:Lim I b) (j:Lim J c) (l:Lim F x) (h:Lim G y)
    (o:Edge E b c x y f X₀ Y₀) {T₀:Nat → Nat → R → R} (a:∀n,Ident (T₀ n) (A₀ n)) :
    ∃ m:Nat → R → R, Ident m f ∧ ∀ k,Across (fun n=>T₀ n k) (m k) := by
  have w (r:R) (p:0<r) := convergence hc e q k i j l h p
    (a:=X₀ 0 r) (b':=Y₀ 0 r) (by intro z u v;rw [←v,o.n z u]) (by intro z u v;rw [←v,o.d z u])
  have s : Contrast.Pair (joins X₀ U₀) (joins Y₀ V₁) := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro t a;cases a with
      | none=>exact o.num.1 t
      | some n=>exact (q n).num.1 t
    · intro t a;cases a with
      | none=>exact o.den.1 t
      | some n=>exact (q n).den.1 t
    · intro a;cases a with
      | none=>exact o.pos hc e
      | some n=>exact (q n).pos
    · exact moving hc o.num (fun n=>(q n).num) (fun r p=>(w r p).1)
    · exact moving hc o.den (fun n=>(q n).den) (fun r p=>(w r p).2)
  obtain ⟨m,u,v,z⟩ := s.quotient
  refine ⟨fun k=>m k none,⟨u none,?_⟩,?_⟩
  · intro r p
    apply strip (o.pos hc e r (le_of_lt p))
    exact (z none r (le_of_lt p)).symm.trans (o.eq r p)
  intro t r W l₀ p d
  apply (v t l₀ p d).congr _ rfl
  intro n
  apply (u (some n)).eq (a n).1 _ t (p n)
  intro r b
  rw [(a n).2 r b]
  apply strip ((q n).pos r (le_of_lt b))
  exact (z (some n) r (le_of_lt b)).symm.trans ((q n).eq r b)

theorem ladder (hc:CompleteUnit R) (e:Switch.BM.Exponential E)
    (g:Arbor.Medium w₀ w₁ w₂ b c x y K) :
    ∃ m,Ident m (g.meanTable hc 0) := by
  obtain ⟨X,Y,p⟩ := build hc e g
  have s : Contrast.Pair (fun t _=>X t) (fun t _=>Y t) :=
    ⟨fun t _=>p.num.1 t,fun t _=>p.den.1 t,fun _=>p.pos,
      moving hc p.num (fun _=>p.num) (fun _ _=>Lim.const _),
      moving hc p.den (fun _=>p.den) (fun _ _=>Lim.const _)⟩
  obtain ⟨m,u,v,z⟩ := s.quotient
  refine ⟨_,u none,?_⟩
  intro r b
  apply strip (p.pos r (le_of_lt b))
  exact (z none r (le_of_lt b)).symm.trans (p.eq r b)
end Contrast
