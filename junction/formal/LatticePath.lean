import OpticPr
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge DiskProof Moments
namespace Optical.Lattice
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y γ : R} {n k j i m N : Nat}
  {p q f g : Nat → R} {u v z U V W : C R}

variable {u' v' z' : C R} {δ ε Δ τ α β η J A D H : R}

variable {P Q M M' : C R}

open Short.RI Short.Vol Correct.Barrier
variable {F G : R → C R} {A₁ A₂ σ G₀ : R → R}

theorem pathUnit (p : CP L F (fun t => G t*F t)) (hc : CompleteUnit R)
    (l : 0≤s) (j : s≤L) (m : ∀ t,0<t → t<L → 0≤(G t).re)
    (q : F L=real 1) : mag (F s)≤1 := by
  obtain ⟨_,_,a,b,i⟩ := p
  have y := riseOpen hc ((a.product a hc).plus (b.product b hc) hc) l j (le_refl _) (by
    intro t j k
    obtain ⟨u,v⟩ := i t (by grind) k
    have h := mul_nonneg (m t (by grind) k) (show 0≤(F t).re^2+(F t).im^2 by
      have := sq_nonneg (a:=(F t).re);have := sq_nonneg (a:=(F t).im);grind)
    rw [mulRe] at u;rw [mulIm] at v
    unfold flux;rw [←u,←v];grind)
  rw [q,realRe,realIm] at y
  apply sq_le zero_le_one
  rw [magSq];grind

theorem pathAxis (p : Pr L A₁ A₂) (q : Pr L G₀ σ) (hc : CompleteUnit R)
    (l : 0≤s) (j : s≤L) (m : ∀ t,0<t → t<L → 0≤σ t) (o : G₀ 0=0)
    (y : 0≤A) (u : ∀ t,0<t → t<L → -(A*σ t)≤A₂ t ∧ A₂ t≤A*σ t) :
    -(A*G₀ L)≤A₁ L-A₁ s ∧ A₁ L-A₁ s≤A*G₀ L := by
  have := mul_nonneg y (show 0≤G₀ s by rw [←o]; exact riseOpen hc q (le_refl _) l j (fun t i k => m t i (by grind)))
  have := riseOpen hc ((q.scale hc A).plus p hc) l j (le_refl _) (by
    intro t i k
    have := u t (by grind) k
    grind)
  have := riseOpen hc ((q.scale hc A).minus p hc) l j (le_refl _) (by
    intro t i k
    have := u t (by grind) k
    grind)
  grind

theorem pathBound (p : CP L F G) (q : Pr L G₀ σ) (hc : CompleteUnit R)
    (l : 0≤s) (j : s≤L) (m : ∀ t,0<t → t<L → 0≤σ t) (o : G₀ 0=0)
    (y : 0≤A) (u : ∀ t,0<t → t<L → mag (G t)≤A*σ t) :
    mag (F L-F s)≤2*A*G₀ L := by
  obtain ⟨a,b,i,k,e⟩ := p
  have h := pathAxis i q hc l j m o y (by
    intro t l n; rw [←(e t l n).1]
    have := (coordinates (G t)).1;have := u t l n;grind)
  have g := pathAxis k q hc l j m o y (by
    intro t l n; rw [←(e t l n).2]
    have := (coordinates (G t)).2;have := u t l n;grind)
  apply sq_le (by grind)
  rw [magSq,subRe,subIm]
  have := mul_nonneg (show 0≤A*G₀ L-((F L).re-(F s).re) by grind)
    (show 0≤A*G₀ L+((F L).re-(F s).re) by grind)
  have := mul_nonneg (show 0≤A*G₀ L-((F L).im-(F s).im) by grind)
    (show 0≤A*G₀ L+((F L).im-(F s).im) by grind)
  have := sq_nonneg (a:=A*G₀ L)
  grind
#print axioms pathBound
end Optical.Lattice
