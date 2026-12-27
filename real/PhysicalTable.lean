import PhysicalDerivative
import DepthOrder
import Certified

noncomputable section
namespace RealRestart
open Optical.Taper
variable {K u L₁ L₂ x y t : ℝ} {k : ℕ}

open Prism.JunctionLink Arbor
variable {w v z : ℝ→ℝ} {b c : ℝ}

theorem meanDerivatives (g : Medium w v z b c L₁ L₂ K) (n : ℕ) :
    ∀ x:ℝ,0<x → iteratedDeriv n (physicalMean g complete) x =
                    (-1:ℝ)^n*(n.factorial:ℝ)*g.meanTable complete n x:=by
  induction n with
  | zero =>
    intro x p
    rw [iteratedDeriv_zero,(RealRestart.canonical g).positive _ p]
    simp
  | succ n ih =>
    intro x p
    have d:=ordinary ((g.solved complete).2 (n+1) n (by omega)) p
    have e:=liftDerivative ih p (d.const_mul ((-1:ℝ)^n*(n.factorial:ℝ)))
    rw [iteratedDeriv_succ,e.deriv,Nat.factorial_succ,pow_succ,Nat.cast_mul]
    ring

theorem orderOfZero (g:Medium w v z b c L₁ L₂ K) (p:0<x) (n:ℕ) :
    iteratedDeriv n (physicalMean g complete) x=0 ↔ g.meanTable complete n x=0:=by
  rw [meanDerivatives g n x p]
  have h : (n.factorial:ℝ)≠0:=by exact_mod_cast Nat.factorial_ne_zero n
  simp [h]

def StationaryList (f:ℝ→ℝ) (n:ℕ) (s:ℕ→ℝ) :=
  (∀i,i<n → 0<s i) ∧ (∀i j,i≤j → j<n → s i≤s j) ∧
    ∀i j,i≤j → j<n → s i=s j → iteratedDeriv (j-i+1) f (s i)=0

theorem fromList (g:Medium w v z b c L₁ L₂ K) {n:ℕ} {s:ℕ→ℝ}
    (h:StationaryList (physicalMean g complete) n s) :
    Moments.Roots (Moments.Stationary (g.meanTable complete)) n (s (n-1)) s:=by
  refine ⟨fun i l=>⟨h.1 i l,h.2.1 _ _ (by omega) (by omega)⟩,h.2.1,?_⟩
  intro i j l u e
  exact (orderOfZero g (h.1 i (by omega)) _).mp (h.2.2 i j l u e)

theorem regularMinimum {f:ℝ→ℝ} {qs:List ℝ} (nd:Depth.Nondegenerate f qs)
    (p:x∈qs) : 0<x ∧ HasDerivAt f 0 x ∧ 0<deriv (deriv f) x:=by
  obtain ⟨F,l,v,h⟩:=nd
  obtain ⟨a,b,c⟩:=h _ p
  have w (z:ℝ) (q:0<z) : HasDerivAt f (F z).d z:=
    liftDerivative (fun y l=>v y l.le) q (short_at l.diff q)
  have i:=w x a
  rw [b] at i
  have j:=liftDerivative (fun z q=>(w z q).deriv) a (short_at l.twice a)
  exact ⟨a,i,by rw [j.deriv];exact c⟩
#print axioms meanDerivatives
#print axioms fromList
#print axioms regularMinimum
end RealRestart
