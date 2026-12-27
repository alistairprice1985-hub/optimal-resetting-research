import DelayAttain
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper Degree Sharp
namespace Delay
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {m : Nat} {a h t x : R} {M : R → R}

theorem changePoly {n : Nat} {f g df dg : Fn R} (hf : Poly n f df)
    (a : ∀ t r, f t r = g t r) (b : ∀ t r, df t r = dg t r) : Poly n g dg := by
  rw [←show f = g from funext fun t => funext (a t),←show df = dg from funext fun t => funext (b t)]
  exact hf

theorem addPoly {n : Nat} {f g df dg : Fn R} (hf : Poly n f df) (hg : Poly n g dg) :
    Poly n (fun t r => f t r+g t r) (fun t r => df t r+dg t r) := by
  induction hf generalizing g dg with
  | zero =>
    cases hg
    simpa only [Semiring.add_zero] using (Poly.zero (R:=R))
  | step a b hb _ ih =>
    cases hg with
    | step c d hd p =>
      have q := Poly.step (a+c) (fun t => b t+d t) (hb.add hd) (ih p)
      apply changePoly q <;> intro t r <;> grind

theorem scaleTime {n : Nat} {f df : Fn R} (hf : Poly n f df) :
    Poly n (fun t r => -t*f t r) (fun t r => -t*df t r) := by
  induction hf with
  | zero => simpa only [Semiring.mul_zero] using (Poly.zero (R:=R))
  | step a b hb _ ih =>
    have q := Poly.step 0 (fun t => -(a+t*b t)) (((Bdd.const a).add (Bdd.time.mul hb)).neg) ih
    apply changePoly q <;> intro t r <;> grind

theorem pad {n : Nat} {f df : Fn R} (hf : Poly n f df) : Poly (n+1) f df := by
  induction hf with
  | zero => exact Bridge.prepend 0 0 Poly.zero (by intros; grind) (by intros; grind)
  | step a b hb _ ih => exact Poly.step a b hb ih

theorem Wfit (m : Nat) (a h : R) : Fits (m+3) (fun _ => W m a h) := by
  have d : Fits (m+3) (fun _ => D m a) := by
    apply ((Serial.denominatorFits (m+1)).affine (Good.const a) 1).eq
    intro t r; unfold D; grind
  obtain ⟨u,hu,_⟩ := Bridge.power h (m+2)
  exact (d.scale (Good.const (1-h))).add ⟨_,hu⟩

def dP (m : Nat) (a h : R) (dw : Fn R) (t r : R) :=
  h*r^(m+1)*(((m+2:Nat):R)+(((m+2:Nat):R)+1)*r)-t*(W m a h r+r*dw t r)

theorem dp {dw : Fn R} (hw : Poly (m+3) (fun _ => W m a h) dw) :
    Poly (m+4) (P m a h) (dP m a h dw) := by
  obtain ⟨d,hp,k⟩ := Bridge.power h (m+1)
  have p : Poly (m+3) (fun (_:R) r => h*r^(m+2))
      (fun _ r => ((m+2:Nat):R)*h*r^(m+1)) := by
    apply Bridge.prepend 0 0 hp
    · intro t r; rw [Semiring.pow_succ r (m+1)]; grind
    · intro t r; dsimp only; rw [Semiring.natCast_succ (m+1),k]; grind
  have u : Poly (m+4) (fun (_:R) r => h*r^(m+2)*r)
      (fun _ r => (((m+2:Nat):R)+1)*h*r^(m+2)) := by
    apply Bridge.prepend 0 0 p
    · intros; grind
    · intro t r; rw [Semiring.pow_succ r (m+1)]; grind
  have v : Poly (m+4) (fun (_:R) r => r*W m a h r)
      (fun t r => W m a h r + r*dw t r) := by
    apply Bridge.prepend 0 0 hw <;> intros <;> grind
  have q := addPoly (addPoly (pad p) u) (scaleTime v)
  apply changePoly q
  · intro t r; unfold P; grind
  · intro t r; unfold dP; rw [Semiring.pow_succ r (m+1)]; grind

def E (m : Nat) (a h t x : R) :=
  ((m+2:Nat):R)*h*x^(m+1)-t*W m a h 0

theorem station {dw dg u : Fn R}
    (hw : Poly (m+3) (fun _ => W m a h) dw)
    (hg : Poly (m+4) (fun _ => G m a h) dg)
    (hu : ∀ x, W m a h x = W m a h 0 + x*u 0 x)
    (f : Data m a h t M) (hx : Minimizes M x) :
    E m a h t x * G m a h x =
      t*x*((u 0 x+dw t x)*G m a h x-W m a h x*dg t x)
      +h*x^(m+1)*x*((1+x)*dg t x-(((m+2:Nat):R)+1)*G m a h x) := by
  obtain ⟨xp,xu,_,_⟩ := sides f hx
  have ht := f.tp
  have := mul_le_mul_of_nonneg_left
    (powLarge (x:=(3:R)) (by grind) (m+2) (by omega)) (show 0 ≤ t by grind)
  have := f.small
  have := f.hu
  have gt (y:R) (hy:0≤y) : 0 < G m a h y := by
    obtain ⟨a,b,_⟩ := compare f hy
    have := f.ap
    grind
  have hl : Minimum (P m a h) (fun _ => G m a h) t x := by
    refine ⟨x,xp,?_⟩
    intro d l r
    have hd : 0 ≤ x+d := by grind
    have h1 := mul_pos (gt x hx.1) (gt (x+d) hd)
    have := mul_le_mul_of_nonneg_left (hx.2 (x+d) hd)
      (show 0 ≤ G m a h x*G m a h (x+d) by grind)
    rw [←f.eq x hx.1,←f.eq (x+d) hd]
    grind
  have hs := stationary (dp hw) hg (by grind) (by grind) (by grind) (by grind) hl
  rw [dP,P,Semiring.pow_succ x (m+1)] at hs
  unfold E
  have := hu x
  grind

theorem rate (m : Nat) (a h : R) :
    ∃ C : R, 0 < C ∧ ∀ t x : R, ∀ M : R → R, Data m a h t M → Minimizes M x →
      -(C*t*x) ≤ E m a h t x * G m a h x ∧ E m a h t x * G m a h x ≤ C*t*x := by
  obtain ⟨dw,hw⟩ := Wfit m a h
  obtain ⟨dg,hg⟩ := (fits m a h).2
  obtain ⟨u,bu,hu⟩ := separate hw
  obtain ⟨bw,bdw⟩ := bounded hw
  obtain ⟨bg,bdg⟩ := bounded hg
  obtain ⟨U,up,Ubound⟩ := (((freeze bu).add bdw).mul bg).add (bw.mul bdg).neg
  obtain ⟨V,vp,Vbound⟩ := (((Bdd.const 1).add Bdd.rate).mul bdg).add
    ((Bdd.const (((m+2:Nat):R)+1)).mul bg).neg
  have pos := powLarge (x:=(3:R)) (by grind) (m+2) (by omega)
  have pv := mul_pos (show (0:R)<3^(m+2) by grind) vp
  refine ⟨U+3^(m+2)*V,by grind,?_⟩
  intro t x M f hx
  obtain ⟨xp,xu,ub,_⟩ := sides f hx
  have ht := f.tp
  have := mul_le_mul_of_nonneg_left pos (show 0 ≤ t by grind)
  have := f.small
  have := f.hu
  have ht1 : t ≤ 1 := by grind
  obtain ⟨l1,r1⟩ := Ubound t x (by grind) ht1 (by grind) (by grind)
  obtain ⟨l2,r2⟩ := Vbound t x (by grind) ht1 (by grind) (by grind)
  have p : 0 ≤ t*x := by have := mul_pos ht xp; grind
  have q := mul_nonneg (mul_nonneg (show 0 ≤ h by have := f.hp; grind)
    (nonnegPow (show 0 ≤ x by grind) (m+1))) (show 0 ≤ x by grind)
  have := mul_le_mul_of_nonneg_left l1 p
  have := mul_le_mul_of_nonneg_left r1 p
  have := mul_le_mul_of_nonneg_left l2 q
  have := mul_le_mul_of_nonneg_left r2 q
  have := mul_le_mul_of_nonneg_right ub (show 0 ≤ x*V by have := mul_pos xp vp; grind)
  rw [station hw hg hu f hx]
  grind

theorem limit (m : Nat) (a h : R) (ha : 0 < a) (hp : 0 < h) (u : R) (hu : 0 < u) :
    ∃ δ : R, 0 < δ ∧ ∀ t x : R, ∀ M : R → R,
      t < δ → Data m a h t M → Minimizes M x →
      0 < x ∧ x < u ∧ -(u*t) ≤ E m a h t x ∧ E m a h t x ≤ u*t := by
  obtain ⟨C,hC,hb⟩ := rate m a h
  obtain ⟨d,hd,du,dc⟩ := smaller hu (mul_pos (mul_pos hu ha) (inv_pos_iff.mpr hC))
  have du' := (lt_mul_inv_iff_mul_lt _ _ hC).mp dc
  have pd (n : Nat) : 0 < d^n := by
    induction n with
    | zero => rw [Semiring.pow_zero]; exact zero_lt_one
    | succ n ih => rw [Semiring.pow_succ]; exact mul_pos ih hd
  have pk : (0:R)<3^(m+2) := by
    have := powLarge (x:=(3:R)) (by grind) (m+2) (by omega)
    grind
  refine ⟨_,mul_pos (mul_pos hp (pd (m+1))) (inv_pos_iff.mpr pk),?_⟩
  intro t x M ts f hx
  obtain ⟨xp,xu,ub,_⟩ := sides f hx
  have td := (lt_mul_inv_iff_mul_lt _ _ pk).mp ts
  have xd : x < d := by
    by_cases e : d ≤ x
    · have := mul_le_mul_of_nonneg_left (powMono (show 0 ≤ d by grind) e (m+1))
        (show 0 ≤ h by grind)
      grind
    grind
  obtain ⟨ag,gg,_⟩ := compare f (show 0 ≤ x by grind)
  have gp : 0 < G m a h x := by grind
  have ht := f.tp
  have := mul_lt_mul_of_pos_right xd hC
  have := mul_le_mul_of_nonneg_left (show a ≤ G m a h x by grind) (show 0 ≤ u by grind)
  have := mul_lt_mul_of_pos_left (show x*C < u*G m a h x by grind) ht
  obtain ⟨lo,hi⟩ := hb t x M f hx
  refine ⟨xp,by grind,?_,?_⟩ <;> apply (mul_le_mul_iff_of_pos_left gp).mp <;> grind

/-- Delay-only sharpness with the exact leading coefficient and an
    explicit relative-error quantifier, for all active state counts m+2. -/
theorem exactDelay (hc : CompleteUnit R) (m : Nat) :
    ∃ (a h : R) (ws : List R), 0 < a ∧ 0 < h ∧ 2*h < 1 ∧
      ws.length=m+2 ∧ (∀ w ∈ ws, 0<w) ∧ ws.sum=1 ∧ duration a ws=1-h ∧
      ∀ u : R, 0 < u → ∃ δ : R, 0 < δ ∧ ∀ t : R, 0<t → t<δ →
      t < h ∧ (∃ x, Minimizes (paidMean a h ws t) x) ∧
      ∀ x, Minimizes (paidMean a h ws t) x →
         0 < x ∧ x < u ∧
         -(u*t) ≤ ((m+2:Nat):R)*h*x^(m+1)-t*((1-h)*a*2^(m+1)) ∧
         ((m+2:Nat):R)*h*x^(m+1)-t*((1-h)*a*2^(m+1)) ≤ u*t := by
  obtain ⟨a,h,ws,ha,au,hp,hu,eq,len,pos,norm,l⟩ := serial (R:=R) m
  refine ⟨a,h,ws,ha,hp,hu,len,pos,norm,mean ha eq norm l,?_⟩
  intro u up
  obtain ⟨δ,dp,dl⟩ := limit m a h ha hp u up
  have pk := powLarge (x:=(3:R)) (by grind) (m+2) (by omega)
  have kp : (0:R)<3^(m+2) := by grind
  obtain ⟨d,hd,ds,dh⟩ := smaller dp (mul_pos hp (inv_pos_iff.mpr kp))
  refine ⟨d,hd,?_⟩
  intro t ht ts
  have small := (lt_mul_inv_iff_mul_lt _ _ kp).mp dh
  have := mul_lt_mul_of_pos_right ts kp
  have := mul_le_mul_of_nonneg_left pk (show 0 ≤ t by grind)
  have f : Data m a h t (paidMean a h ws t) :=
    ⟨ha,au,hp,hu,ht,by grind,objective ha eq norm pos l t⟩
  refine ⟨by grind,existsMin hc f,?_⟩
  intro x hx
  have hlim := dl t x _ (by grind) f hx
  have wz : W m a h 0 = (1-h)*a*2^(m+1) := by
    rw [W,D,Semiring.pow_succ (0:R) (m+1),show (2:R)+0=2 by grind]
    grind
  unfold E at hlim
  rw [wz] at hlim
  exact hlim
#print axioms exactDelay
end Delay
