import LensTransfer
import LensResponse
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

variable {S T A₀ H₁ H₂ : Map R} {w₁ w₂ : R → R} {L₁ L₂ : R}
  {P₀ T₀ V₀ W₀ : R → YLow.Jet R}

structure Model (B d b c L₁ L₂ ε : R) (w₁ w₂ : R → R) (p : Nat → R) (m : Nat)
    (T₀ V₀ W₀ : R → YLow.Jet R) (S T A₀ H₁ H₂ : Map R) : Prop where
  dp : 0<d
  ds : 32*d≤1
  bp : 0<B
  bs : 80≤B*d^2
  ep : ε≤1
  path : Path T₀ V₀ W₀ b c S T A₀
  first : Arm L₁ w₁ H₁
  second : Arm L₂ w₂ H₂
  low : Accuracy B d L₁ 1 ε w₁ p m
  high : Accuracy B d L₂ c ε w₂ (fun _ => 0) 0
  small : cost p m≤1

def error (B d c : R) (S T A H J : Map R) (p : Nat → R) (m : Nat) (y : C R) :=
  let z := freq d y
  let r := rate B z
  shift y z (S r) (T r) (A r) (ideal p m y z) (H r) (real c*J r)

variable (a₀ : Model B d b c L₁ L₂ ε w₁ w₂ p m T₀ V₀ W₀ S T A₀ H₁ H₂)
include a₀

theorem Model.budget (i : Region d u z) :
    Budget u z (S (rate B z)) (T (rate B z)) (A₀ (rate B z)) (ideal p m u z)
      (H₁ (rate B z)) (real c*H₂ (rate B z)) ε := by
  have cap := i.cap a₀.dp a₀.ds a₀.bp a₀.bs
  obtain ⟨F,G,h,w,t,j⟩ := a₀.first.scaled a₀.bp i.acc
  obtain ⟨U,V,k,y,f,l⟩ := a₀.second.scaled a₀.bp i.acc
  have a := a₀.low u z i F G h w t
  have b := a₀.high u z i U V k y f
  rw [zeroIdeal] at b
  rw [show ∀ z:C R,real 1*z=z by intro z;apply Bridge.ext <;>simp <;>grind] at a
  refine ⟨i.control.1,i.disk,a₀.path.first.close _ cap,a₀.path.second.close _ cap,
    a₀.path.third.close _ cap,idealBound a₀.small i,?_,?_,a₀.ep⟩
  · unfold rate;rw [j];exact a
  unfold rate;rw [l];exact b

theorem Model.analytic (i : 4*mag u≤1) :
    (∀ n,Germ n (error B d c S T A₀ H₁ H₂ p m) u) ∧
    mag (error B d c S T A₀ H₁ H₂ p m u)≤256*ε := by
  have r := region a₀.dp a₀.ds i
  have w := a₀.budget r
  refine ⟨?_,w.bound⟩
  intro n
  let g := fun y => rate B (freq d y)
  have j := freqGerm a₀.dp i n
  have k : Germ n g u := (rateGerm B _ n).comp (g:=freq d) j
  have one := Germ.const (n:=n) (u:=u) (real (1:R))
  have y := (j.mul (one.add (valGerm p m n u))).sub one
  have t := r.nonnegative a₀.bp
  exact shiftGerm j ((a₀.path.first.regular n _).comp (g:=g) k)
    ((a₀.path.second.regular n _).comp (g:=g) k) ((a₀.path.third.regular n _).comp (g:=g) k)
    y ((a₀.first.regular _ t n).comp (g:=g) k)
    ((Germ.const (real c)).mul ((a₀.second.regular _ t n).comp (g:=g) k)) w.pos

#print axioms Model.analytic
end Optical.Lens
