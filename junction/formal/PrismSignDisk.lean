import ArborCertified
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short.Vol Short.RI
open Arbor Short.Taylor YLow
namespace Prism
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}
variable {N i j : Nat} {L M X Y E W α β : R}
variable {F G f g u h ρ : R → R}

variable {w₀ w₁ w₂ : R → R} {m : Nat → R → R}
variable {U V P Q : R → Jet R} {j₀ j₁ : Jet R}
variable {α₀ : Nat → R}

open Bridge DiskProof
variable [Euclidean R] {δ : R} {β ν : Nat → R} {m : Nat} {B₀ : Map R}

theorem within (h : 0<δ) (l : rad (32*δ) x y≤(256*δ)^2) :
    mag (C.mk x y)≤288*δ := by
  apply sq_le (by grind)
  rw [magSq]
  dsimp only
  have j := sq_nonneg (a:=y)
  unfold rad at l
  have a := sq_le (a:=x-32*δ) (b:=256*δ) (by grind) (by grind)
  have := mul_le_mul_of_nonneg_right a (le_of_lt h)
  grind

theorem negBand (h : 0<δ) (u : 0<x) (l : x≤64*δ) :
    rad (32*δ) (-x) 0<(256*δ)^2 := by
  unfold rad
  have := mul_pos (show 0<256*δ-(32*δ+x) by grind)
    (show 0<256*δ+(32*δ+x) by grind)
  grind

theorem distinctSeries (a : ∀ i j,i<j → j<n → ν i≠ν j)
    (b : ∀ i,i<n → B₀ (real (ν i))=real 0)
    (h : Germ (n+3) B₀ (C.mk x y)) :
    Series (sq B₀) x y (DiskProof.mult ν x y n) := by
  obtain ⟨T,rfl,s,t⟩ := h.tails
  have l := mult_le ν x y n
  refine ⟨fun i => Re (T i),fun i => Im (T i),⟨fun i hi => StepAt.coordinates (T:=T) (s i (by omega)),
    t (_+3) (by omega),?_⟩,Near.all (fun _ _ => rfl)⟩
  intro j hj
  have e := (multAxis ν x y n).resolve_left (by omega)
  subst y
  obtain ⟨i,k,w,u,d,v⟩ := mult_span hj
  have q : j=0 := by
    by_cases t : i<k
    · exact False.elim ((a _ _ t u) (d.trans v.symm))
    omega
  subst j
  have g := b i (by omega)
  rw [d] at g
  change (T 0 (real x)).re=0 ∧ (T 0 (real x)).im=0
  rw [g]
  exact ⟨rfl,rfl⟩

theorem discData (h : 0<δ) (p : ∀ z,mag z≤288*δ → ∀ j,Germ j B₀ z)
    (a : ∀ i j,i<j → j<m → β i<β j)
    (u : ∀ i,i<m → 0<β i ∧ β i≤64*δ ∧ B₀ (real (-(β i)))=real 0) :
    Deflated (32*δ) (256*δ) (fun i => -(β i)) m (sq B₀) := by
  apply Interior.deflate _ (by grind) (fun i j => negBand h (u _ j).1 (u _ j).2.1)
  · intro x y l
    exact ((p _ (within h (by rw [l]; exact le_refl _)) 0).cont).imp
      (fun _ v => v.squared)
  intro x y l
  exact distinctSeries (fun i j ij hj => by have := a i j ij hj; grind)
    (fun i hi => (u _ hi).2.2) (p _ (within h (le_of_lt l)) _)

#print axioms discData

end Prism
