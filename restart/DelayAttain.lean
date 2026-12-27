import DelaySerial
import Compact
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper Degree Sharp
namespace Delay
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {m : Nat} {a h t x : R} {M : R → R}

theorem fits (m : Nat) (a h : R) :
    Fits (m+4) (P m a h) ∧ Fits (m+4) (fun _ => G m a h) := by
  have d : Fits (m+3) (fun _ => D m a) := by
    apply ((Serial.denominatorFits (m+1)).affine (Good.const a) 1).eq
    intro t r; unfold D; grind
  obtain ⟨u,hu,_⟩ := Bridge.power h (m+2)
  have p : Fits (m+3) (fun (_:R) r => h*r^(m+2)) := ⟨u,hu⟩
  have w : Fits (m+3) (fun _ => W m a h) :=
    (d.scale (Good.const (1-h))).add p
  have g : Good (fun t:R => t) := ⟨0,_,Bdd.const 1,by intros; grind⟩
  constructor
  · apply ((p.affine (Good.const 1) 1).center
      ((w.scale g).affine (Good.const 0) 1) 1).eq
    intro t r; unfold P; grind
  · apply ((d.affine (Good.const 1) h).center (p.affine (Good.const 0) 1) 1).eq
    intro t r; unfold G; grind

structure Data (m : Nat) (a h t : R) (M : R → R) : Prop where
  ap : 0 < a
  au : a < 2
  hp : 0 < h
  hu : 2*h < 1
  tp : 0 < t
  small : t*3^(m+2) < h
  eq : ∀ r, 0 ≤ r → G m a h r*(M r-M 0) = P m a h t r

theorem compare (f : Data m a h t M) (hx : 0 ≤ x) :
    a ≤ D m a x ∧ D m a x ≤ G m a h x ∧
    W m a h x ≤ D m a x ∧ D m a x ≤ 2*W m a h x := by
  have ap := f.ap
  have hp := f.hp
  have hu := f.hu
  have v := Sharp.powLarge (x:=2+x) (by grind) (m+1) (by omega)
  have s := mul_le_mul_of_nonneg_left (show 1 ≤ (2+x)^(m+1) by grind)
    (show 0 ≤ x+a by grind)
  have u : x^(m+2) ≤ D m a x := by
    have k := powMono hx (y:=2+x) (by grind) (m+1)
    have := mul_le_mul_of_nonneg_right k hx
    have := mul_le_mul_of_nonneg_right (show x ≤ x+a by grind)
      (show 0 ≤ (2+x)^(m+1) by grind)
    rw [Semiring.pow_succ x]; unfold D; grind
  have hd : a ≤ D m a x := by unfold D; grind
  have k := mul_le_mul_of_nonneg_left u (show 0 ≤ h by grind)
  have := mul_le_mul_of_nonneg_left k hx
  have := mul_lt_mul_of_pos_right hu (show 0 < D m a x by grind)
  have := mul_nonneg (show 0 ≤ h by grind) (nonnegPow hx (m+2))
  unfold G W
  grind

theorem test (f : Data m a h t M) (hx : 0 < x) (hu : x ≤ 1)
    (hs : 16*x^(m+1)<t*a) : 8*(M x-M 0) < -(t*x) := by
  obtain ⟨u,v,w,j⟩ := compare f (show 0 ≤ x by grind)
  have ap := f.ap
  have hp := f.hp
  have hh := f.hu
  have ht := f.tp
  have e := f.eq x (by grind)
  have hx' := mul_pos ht hx
  have ku := mul_le_mul_of_nonneg_left u (show 0 ≤ t by grind)
  have kl := mul_lt_mul_of_pos_left (show 16*x^(m+1)<t*D m a x by grind) hx
  have kn := mul_le_mul_of_nonneg_left j (show 0 ≤ t*x by grind)
  have kh := mul_le_mul_of_nonneg_left hu (show 0 ≤ h by grind)
  have kh' := mul_lt_mul_of_pos_right (show h*(1+x)<1 by grind)
    (show 0 < x^(m+1)*x by
      have := mul_pos hx hx
      have := mul_pos hx' ap
      have pp (n : Nat) : 0 < x^n := by
        induction n with
        | zero => rw [Semiring.pow_zero]; exact zero_lt_one
        | succ k ih => rw [Semiring.pow_succ]; exact mul_pos ih hx
      exact mul_pos (pp _) hx)
  have hi : G m a h x ≤ 2*D m a x := by
    have := mul_le_mul_of_nonneg_right (show h*x ≤ 1 by grind)
      (show 0 ≤ D m a x by grind)
    have := mul_nonneg (mul_nonneg (show 0 ≤ h by grind) (show 0 ≤ x by grind))
      (nonnegPow (show 0 ≤ x by grind) (m+2))
    unfold G; grind
  have hb := mul_le_mul_of_nonneg_left hi (show 0 ≤ t*x by grind)
  have hk := mul_pos hx' (show 0 < D m a x by grind)
  apply (mul_lt_mul_iff_of_pos_left (show 0 < G m a h x by grind)).mp
  rw [P,Semiring.pow_succ x (m+1)] at e
  grind

theorem large (f : Data m a h t M) (hx : 1 ≤ x) : M 0 ≤ M x := by
  have ua := f.au
  have ht := f.tp
  have hp := f.hp
  have ap := f.ap
  have small := f.small
  have xp : 0 < x := by grind
  have xn : 0 ≤ x := by grind
  obtain ⟨u,v,w,_⟩ := compare f xn
  have ub : D m a x ≤ 3^(m+2)*x^(m+2) := by
    rw [Mixture.powPair (show (3:R)*x=3*x from rfl) (m+2)]
    have k := powMono (x:=2+x) (y:=3*x) (by grind) (by grind) (m+1)
    have := mul_le_mul_of_nonneg_left k (show 0 ≤ x+a by grind)
    have := mul_le_mul_of_nonneg_left (show x+a ≤ 3*x by grind)
      (nonnegPow (show 0 ≤ 3*x by grind) (m+1))
    rw [Semiring.pow_succ]; unfold D; grind
  have e := f.eq x xn
  have tx := mul_pos ht xp
  have hi := mul_le_mul_of_nonneg_left (show W m a h x ≤ 3^(m+2)*x^(m+2) by grind)
    (show 0 ≤ t*x by grind)
  have q := nonnegPow xn (m+2)
  have hs := mul_le_mul_of_nonneg_right (show t*3^(m+2) ≤ h by grind) (mul_nonneg xn q)
  have := mul_nonneg (show 0 ≤ h by grind) q
  apply (mul_le_mul_iff_of_pos_left (show 0 < G m a h x by grind)).mp
  unfold P at e
  grind

theorem competitor (f : Data m a h t M) : ∃ y, 0 ≤ y ∧ y ≤ 1 ∧ M y < M 0 := by
  have h := mul_pos f.tp f.ap
  have hs : (0:R)<16 := by grind
  obtain ⟨y,hy,h1,h2⟩ := smaller (zero_lt_one (R:=R)) (mul_pos h (inv_pos_iff.mpr hs))
  have k := (lt_mul_inv_iff_mul_lt _ _ hs).mp h2
  have l := powSmall (x:=y) (by grind) (by grind) (m+1) (by omega)
  have := test f hy (by grind) (by grind)
  have := mul_pos f.tp hy
  exact ⟨y,by grind,by grind,by grind⟩

theorem existsMin (hc : CompleteUnit R) (f : Data m a h t M) :
    ∃ x, Minimizes M x := by
  obtain ⟨⟨dp,p⟩,⟨dq,q⟩⟩ := fits m a h
  have ht := f.tp
  have h1 := f.small
  have h2 := f.hu
  have hn := powLarge (x:=(3:R)) (by grind) (m+2) (by omega)
  have := mul_le_mul_of_nonneg_left hn (show 0 ≤ t by grind)
  have aux : ∀ y, 0 ≤ y → 0 < G m a h y := by
    intro y hy
    obtain ⟨h,k,_⟩ := compare f hy
    have := f.ap
    grind
  obtain ⟨x,hx,hx1,mn⟩ := polyCompact hc p q (t:=t) (by grind) (by grind) M aux f.eq
  refine ⟨x,hx,?_⟩
  intro y hy
  by_cases h : y ≤ 1
  · exact mn y hy h
  · have := large f (x:=y) (by grind)
    have := mn 0 (by grind) zero_le_one
    grind

theorem sides (f : Data m a h t M) (hx : Minimizes M x) :
    0 < x ∧ x < 1 ∧ h*x^(m+1) ≤ t*3^(m+2) ∧ t*a ≤ (16*8^(m+1))*x^(m+1) := by
  obtain ⟨y,hy,_,hmy⟩ := competitor f
  obtain ⟨xn,mn⟩ := hx
  have hm := mn y hy
  have xp : 0 < x := by grind
  have xu : x < 1 := by
    by_cases e : 1 ≤ x
    · have := large f e; grind
    grind
  obtain ⟨u,v,w,j⟩ := compare f xn
  have ht := f.tp
  have ap := f.ap
  have au := f.au
  have hp := f.hp
  have e := f.eq x xn
  rw [P,Semiring.pow_succ x (m+1)] at e
  have ep : 0 < G m a h x := by grind
  have tx := mul_pos ht xp
  have zero := nonnegPow xn (m+1)
  have nx := mul_nonneg (mul_nonneg (show 0 ≤ h by grind) zero) xn
  have nx2 := mul_nonneg nx xn
  refine ⟨xp,xu,?_,?_⟩
  · have hi : D m a x ≤ 3^(m+2) := by
      have b := powMono (x:=2+x) (y:=3) (by grind) (by grind) (m+1)
      have := mul_le_mul_of_nonneg_left b (show 0 ≤ x+a by grind)
      have := mul_le_mul_of_nonneg_left (show x+a ≤ 3 by grind)
        (nonnegPow (show (0:R) ≤ 3 by grind) (m+1))
      rw [Semiring.pow_succ]; unfold D; grind
    have := mul_le_mul_of_nonneg_left (show W m a h x ≤ 3^(m+2) by grind)
      (show 0 ≤ t*x by grind)
    have := mul_neg_of_pos_of_neg ep (show M x - M 0 < 0 by grind)
    apply (mul_le_mul_iff_of_pos_left xp).mp
    grind
  · have low : -(t*x) ≤ M x - M 0 := by
      have := mul_le_mul_of_nonneg_left (show W m a h x ≤ G m a h x by grind)
        (show 0 ≤ t*x by grind)
      apply (mul_le_mul_iff_of_pos_left ep).mp
      grind
    rw [Semiring.mul_assoc, Mixture.powPair (show (8:R)*x=8*x from rfl) (m+1)]
    by_cases h8 : 8*x ≤ 1
    · by_cases hsmall : 16*(8*x)^(m+1)<t*a
      · have := test f (x:=8*x) (by grind) h8 hsmall
        have := mn (8*x) (by grind)
        grind
      grind
    · have := powLarge (x:=8*x) (by grind) (m+1) (by omega)
      have := mul_le_mul_of_nonneg_left
        (powLarge (x:=(3:R)) (by grind) (m+2) (by omega)) (show 0 ≤ t by grind)
      have := f.small
      have := f.hu
      have := mul_lt_mul_of_pos_left au ht
      grind

/-- Fixed active rates and fixed starting distribution. The only control
    is the delay h-t. The two inequalities exclude every faster power. -/
theorem sharp (hc : CompleteUnit R) (m : Nat) :
    ∃ (a h : R) (ws : List R), 0 < a ∧ 0 < h ∧ 2*h < 1 ∧
      ws.length=m+2 ∧ (∀ w ∈ ws, 0<w) ∧ ws.sum=1 ∧ duration a ws=1-h ∧
      ∀ t : R, 0 < t → t*3^(m+2) < h →
      (∃ x, Minimizes (paidMean a h ws t) x) ∧
      (∀ x, Minimizes (paidMean a h ws t) x →
        0 < x ∧ x < 1 ∧ h*x^(m+1) ≤ t*3^(m+2) ∧ t*a ≤ (16*8^(m+1))*x^(m+1)) := by
  obtain ⟨a,h,ws,ha,au,hp,hu,eq,len,pos,norm,l⟩ := serial (R:=R) m
  refine ⟨a,h,ws,ha,hp,hu,len,pos,norm,mean ha eq norm l,?_⟩
  intro t ht hs
  have f : Data m a h t (paidMean a h ws t) :=
    ⟨ha,au,hp,hu,ht,hs,objective ha eq norm pos l t⟩
  exact ⟨existsMin hc f, fun _ hx => sides f hx⟩
#print axioms sharp
end Delay
