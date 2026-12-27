import FixedLensBudget
import FixedEnd
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Bridge DiskProof Moments
open Short.RI Short.Vol Short.Taylor Optical Correct.Barrier
namespace Optical.Lens
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y γ : R} {n k j i m N : Nat}
  {p q : Nat → R} {f w F G : R → R} {u v z U V W : C R}

variable {α β : R → Nat → R} {δ ε Δ τ A D K : R} {P Q Y₀ : R → C R} {Z : C R}

variable {S T A₀ H₁ H₂ : Map R} {w₁ w₂ : R → R} {L₁ L₂ : R}
  {P₀ T₀ V₀ W₀ : R → YLow.Jet R}

variable {g e₁ e₂ : R}

theorem factorWide (h : Factor S) (ap : 0≤a) (ac : a≤2) (k : 16*mag z≤1) :
    mag (real a*S z)≤3 := by
  have u := h.close z k
  have v := floorSub (S z) (real 1)
  rw [magReal zero_le_one] at v
  rw [magMul,magReal ap]
  have := mul_le_mul_of_nonneg_right ac (magNN (S z))
  grind

/-- The error in the admittances is measured in the two native arm units.
    The scalar weights are attached to the path factors. -/
structure WideModel (B d a g e₁ e₂ L₁ L₂ ε : R) (w₁ w₂ : R → R) (p : Nat → R)
    (m : Nat) (S T A₀ H₁ H₂ : Map R) : Prop where
  dp : 0<d
  ds : 32*d≤1
  bp : 0<B
  bs : 80≤B*d^2
  ep : ε≤1
  sf : Factor S
  tf : Factor T
  af : Factor A₀
  ap : 0≤a
  ac : a≤2
  gp : 0≤g
  gc : g≤2
  first : Arm L₁ w₁ H₁
  second : Arm L₂ w₂ H₂
  low : Accuracy B d L₁ e₁ ε w₁ p m
  high : Accuracy B d L₂ e₂ ε w₂ (fun _ => 0) 0
  small : cost p m≤1

def wideError (B d a g e₁ e₂ : R) (S T A H J : Map R) (p : Nat → R) (m : Nat) (y : C R) :=
  let z := freq d y
  let r := rate B z
  shift y z (real a*S r) (real g*T r) (A r) (ideal p m y z) (real e₁*H r) (real e₂*J r)

variable (w₀ : WideModel B d a g e₁ e₂ L₁ L₂ ε w₁ w₂ p m S T A₀ H₁ H₂)
include w₀

theorem WideModel.budget (i : Region d u z) :
    WideBudget u z (real a*S (rate B z)) (real g*T (rate B z)) (A₀ (rate B z))
      (ideal p m u z) (real e₁*H₁ (rate B z)) (real e₂*H₂ (rate B z)) ε := by
  have cap := i.cap w₀.dp w₀.ds w₀.bp w₀.bs
  obtain ⟨F,G,h,w,t,j⟩ := w₀.first.scaled w₀.bp i.acc
  obtain ⟨U,V,k,y,f,l⟩ := w₀.second.scaled w₀.bp i.acc
  have q := w₀.low u z i F G h w t
  have v := w₀.high u z i U V k y f
  rw [zeroIdeal] at v
  refine ⟨i.control.1,i.disk,factorWide w₀.sf w₀.ap w₀.ac cap,
    factorWide w₀.tf w₀.gp w₀.gc cap,w₀.af.close _ cap,idealBound w₀.small i,?_,?_,w₀.ep⟩
  · unfold rate; rw [j]; exact q
  unfold rate; rw [l]; exact v

theorem WideModel.analytic (i : 4*mag u≤1) :
    (∀ n,Germ n (wideError B d a g e₁ e₂ S T A₀ H₁ H₂ p m) u) ∧
    mag (wideError B d a g e₁ e₂ S T A₀ H₁ H₂ p m u)≤256*ε := by
  have r := region w₀.dp w₀.ds i
  have w := w₀.budget r
  refine ⟨?_,w.bound⟩
  intro n
  let f := fun y => rate B (freq d y)
  have j := freqGerm w₀.dp i n
  have k : Germ n f u := (rateGerm B _ n).comp (g:=freq d) j
  have one := Germ.const (n:=n) (u:=u) (real (1:R))
  have y := (j.mul (one.add (valGerm p m n u))).sub one
  have t := r.nonnegative w₀.bp
  exact shiftGerm j ((Germ.const (real a)).mul ((w₀.sf.regular n _).comp (g:=f) k))
    ((Germ.const (real g)).mul ((w₀.tf.regular n _).comp (g:=f) k))
    ((w₀.af.regular n _).comp (g:=f) k) y
    ((Germ.const (real e₁)).mul ((w₀.first.regular _ t n).comp (g:=f) k))
    ((Germ.const (real e₂)).mul ((w₀.second.regular _ t n).comp (g:=f) k)) w.pos

variable {s₁ : Segment w₁ L₁ K} {s₂ : Segment w₂ L₂ K}

theorem WideModel.agree (o : Solver s₁) (q : Solver s₂)
    (hy : 4*mag (real y)≤1) (hx : x*(d*(1-y))=1+y) (hr : B*r=x^2-1) (l : 0≤r)
    (hs : S (real r)=real s) (ht : T (real r)=real t) (ha : A₀ (real r)=real h) :
    wideError B d a g e₁ e₂ S T A₀ H₁ H₂ p m (real y)=
      real (Taper.error y x (a*s) (g*t) h (direct p m y x)
        (r*(e₁*o.model.rho r)) (r*(e₂*q.model.rho r))) := by
  have u := w₀.budget (region w₀.dp w₀.ds hy)
  have e := freq_real hy w₀.dp hx
  have k := rate_real hr w₀.bp
  have v := w₀.first.solve o l
  have w := w₀.second.solve q l
  have scale (x y : R) : real x*real y=real (x*y) := by
    apply Bridge.ext <;>simp <;>grind
  have scale' (x y : R) : real x*real (r*y)=real (r*(x*y)) := by
    apply Bridge.ext <;>simp <;>grind
  unfold wideError
  dsimp only
  rw [e,k,hs,ht,ha,v,w,scale a s,scale g t,scale' e₁,scale' e₂] at u ⊢
  have pos := u.pos
  have eq := u.identity
  rw [bottomReal] at pos eq
  rw [idealReal] at eq ⊢
  rw [changeReal] at eq
  exact divideReal pos eq

#print axioms WideModel.analytic
#print axioms WideModel.agree
end Optical.Lens
