import LatticePath
import PrismContinue
import WitnessInverse
import BridgeSeriesOps
import OpticPoly
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge DiskProof Moments
open Short.RI Short.Vol Short.Taylor Optical Correct.Barrier
namespace Optical.Lens
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y γ : R} {n k j i m N : Nat}
  {p q : Nat → R} {f g w F G : R → R} {u v z U V W : C R}

variable {α β : R → Nat → R} {δ ε Δ τ A D K : R} {P Q Y₀ : R → C R} {Z : C R}

def Uniform (L : R) (u : Nat → R → R) (f : R → R) :=
  ∀ ε : R, 0<ε → ∃ n, ∀ k,n≤k → ∀ x, Inside L x → -ε≤f x-u k x ∧ f x-u k x≤ε

variable {u₀ v₀ : Nat → R → R}

theorem Uniform.reg (e : Uniform L u₀ f) (b : ∀ n, Reg L (u₀ n)) : Reg L f := by
  intro t l
  obtain ⟨δ,h,j⟩ := posSlice l (show (0:R)≤3 by grind)
  obtain ⟨n,v⟩ := e δ h
  obtain ⟨F,p⟩ := b n δ h
  refine ⟨F,p.inc,?_⟩
  intro x y a b c
  have := v n (le_refl _) x ⟨a,le_trans b c⟩
  have := v n (le_refl _) y ⟨le_trans a b,c⟩
  have := p.diff x y a b c
  grind

theorem Uniform.primitive (e : Uniform L u₀ f) (q : Uniform L v₀ g)
    (b : ∀ n, Pr L (v₀ n) (u₀ n)) (hc : CompleteUnit R) : Pr L g f := by
  have r := e.reg (fun n => (b n).ok)
  refine ⟨r,?_⟩
  intro x i
  have l := i.1
  have j (ε : R) (h : 0<ε) :
      -(ε*(x+2))≤g x-g 0-I f x ∧ g x-g 0-I f x≤ε*(x+2) := by
    obtain ⟨n,a⟩ := e ε h
    obtain ⟨m,c⟩ := q ε h
    have z := c (n+m) (by omega) x i
    have y := c (n+m) (by omega) 0 ⟨le_refl _,le_trans i.1 i.2⟩
    have w := ((Pr.primitive r hc).minus (b (n+m)) hc).increment (x:=-ε) (y:=ε) hc
      (le_refl _) i.1 i.2 (fun t d e => a _ (by omega) t ⟨d,le_trans e i.2⟩)
    rw [r.zero hc (le_trans i.1 i.2)] at w
    grind
  have v := tight (x:=g x-g 0) (y:=I f x) (show 0<x+2 by grind) (by
    intro ε h;have := j ε h;grind)
  have := tight (x:=I f x) (y:=g x-g 0) (show 0<x+2 by grind) (by
    intro ε h;have := j ε h;grind)
  grind

theorem tailPart {x : Nat → C R} (q : ∀ i, mag (x i)≤p i) (h : k≤n) :
    mag (total x n-total x k)≤partialSum p n-partialSum p k := by
  induction h with
  | refl => rw [magIdent];grind
  | @step n _ ih =>
    rw [total,partialSum,show ∀ x y z:C R,x+y-z=x-z+y by
      intros;apply Bridge.ext <;>simp <;>grind]
    exact le_trans (cnorm ih (q n)) (by grind)

theorem allTails {ξ : R → Nat → C R} (c : CompleteUnit R)
    (h : ∀ x, Inside L x → Summed (ξ x) (P x)) (b : ∀ x, Inside L x → ∀ i,mag (ξ x i)≤p i)
    (i : ∀ j,0≤p j) (j : ∀ n,partialSum p n≤B) :
    ∀ ε:R,0<ε → ∃ k,∀ n,k≤n → ∀ x,Inside L x → mag (P x-total (ξ x) n)≤ε := by
  obtain ⟨v,a⟩ := nonnegSum c i j
  intro ε l
  obtain ⟨δ,o,d⟩ := posSlice l (show (0:R)≤2 by grind)
  obtain ⟨k,f⟩ := a.approx i o
  refine ⟨k,?_⟩
  intro n y x w
  obtain ⟨m,t⟩ := h x w δ o
  have z := tailPart (b x w) (show n≤m+n by omega)
  have := a.1 (m+n)
  have := f n y
  rw [show P x-total (ξ x) n=(P x-total (ξ x) (m+n))+(total (ξ x) (m+n)-total (ξ x) n) by
    apply Bridge.ext <;>simp <;>grind]
  exact le_trans (cnorm (le_of_lt (t (m+n) (by omega))) z) (by grind)

#print axioms Uniform.primitive
#print axioms allTails
end Optical.Lens
