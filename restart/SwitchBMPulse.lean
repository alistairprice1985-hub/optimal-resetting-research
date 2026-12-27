import SwitchBMFinite
open Std Lean.Grind Lean.Grind.OrderedRing Upper Lean.Grind.Field.IsOrdered Critical
namespace Switch.BM
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {x y z a b c p q s t r h : R} {n k : Nat}
variable {f g u v : R → R}
variable {E : R → R}
variable {F G : R → R → R} {ws : List (R → R)}
open FirstStep
variable {μ ν : List (R × R)}

variable {d ε u₀ v₀ : R}

def pulse (E : R → R) (x : R) := x*x*E (-x)
def shade (E : R → R) (x : R) := 1-E (-x)

theorem shadePos (e : Exponential E) (h : 0<x) : 0<shade E x := by
  have := e.strict (show -x<0 by grind)
  unfold shade; have := e.zero; grind

theorem shadeHalf (e : Exponential E) (h : 1≤x) : 1≤2*shade E x := by
  have d := heatSmall e x 1
  unfold heat at d; rw [show -x*1= -x by grind] at d
  have := mul_le_mul_of_nonneg_right h (le_of_lt (e.pos (-x)))
  unfold shade; grind

theorem shadeLe (e : Exponential E) (h : x≤y) : shade E x≤shade E y := by
  unfold shade
  by_cases z : y=x
  · grind
  have := e.strict (show -y< -x by grind); grind

theorem pulseFade (e : Exponential E) : Fades (pulse E) := by
  have h := Horner.step (Nice.const (0:R)) (Horner.step (Nice.const 0) (Horner.nil (Nice.const (1:R))))
  apply (h.fade 0 e (show (0:R)<1 by grind)).equalAfter 0
  intro x _
  unfold pulse heat
  rw [show -x*1= -x by grind]; grind

theorem inversePeak (hc : CompleteUnit R) (e : Exponential E) (n : Nice g)
    (h : ∀ x,0<x → shade E x≤g x) :
    ∃ a u, 0<a ∧ 0<u ∧ a*pulse E u=g u ∧ ∀ x,0<x → a*pulse E x≤g x := by
  have p : ∀ x,0<x → 0<g x := fun x d => lt_of_lt_of_le (shadePos e d) (h x d)
  have pp : ∀ x,0<x → 0<pulse E x := fun _ d => mul_pos (mul_pos d d) (e.pos _)
  let M := fun x => pulse E x/g x
  have eq (x : R) (l : 0<x) : M x*g x=pulse E x := denom (p _ l)
  have mp : ∀ x,0<x → 0<M x := by
    intro x l
    apply (mul_lt_mul_iff_of_pos_right (p x l)).mp
    rw [eq _ l]; have := pp x l; grind
  have r : Nice (pulse E) := by
    have z : pulse E=(fun x => x*x*heat E 1 x) := by
      funext; unfold pulse heat; rw [show ∀ t : R, -1*t= -t by intros; grind]
    rw [z]
    exact (Nice.id.mul .id).mul ((Pair.heat e).sec _)
  have op := zero_lt_one (R:=R)
  have v := mp 1 op
  obtain ⟨l,lp,i,j⟩ := smaller v op
  obtain ⟨w,m⟩ := pulseFade e (M 1/2) (by
    apply (mul_lt_mul_iff_of_pos_right (show (0:R)<2 by grind)).mp
    rw [denom (by grind)]; grind)
  obtain ⟨b,bp,k⟩ := large 1 w
  obtain ⟨u,ul,ub,y⟩ := attain hc (show l<b by grind) r.neg n (fun t d _ => p t (by grind))
  have bound (x : R) (i : l≤x) (j : x≤b) : M x≤M u := by
    have := y x i j
    unfold M
    rw [Field.div_eq_mul_inv,Field.div_eq_mul_inv] at this ⊢; grind
  have up : 0<u := by grind
  have t := mp _ up
  have inv := Field.inv_mul_cancel (a:=M u) (by grind)
  refine ⟨(M u)⁻¹,u,inv_pos_iff.mpr t,up,?_,?_⟩
  · rw [←eq u up]; grind
  intro x xp
  apply (mul_le_mul_iff_of_pos_left t).mp
  rw [show M u*((M u)⁻¹*pulse E x)=pulse E x by grind]
  by_cases z : l≤x ∧ x≤b
  · have d := mul_le_mul_of_nonneg_right (bound x z.1 z.2) (le_of_lt (p x xp))
    rw [eq _ xp] at d; exact d
  have v0 := bound 1 (le_of_lt j) (le_of_lt bp)
  by_cases z0 : x<l
  · have d := heatSmall e x 1
    unfold heat at d; rw [show -x*1= -x by grind] at d
    have := mul_le_mul_of_nonneg_left d (le_of_lt xp)
    have o := mul_le_mul_of_nonneg_left (h x xp) (le_of_lt xp)
    have := mul_le_mul_of_nonneg_right (show x≤M u by grind) (le_of_lt (p x xp))
    unfold shade at o; unfold pulse; grind
  have := (m x (by grind)).2
  have := h x xp; have := shadeHalf e (show 1≤x by grind)
  have := mul_le_mul_of_nonneg_left (show 1≤2*g x by grind) (le_of_lt t)
  have : M 1/2*2=M 1 := denom (by grind)
  grind

structure Profile (E : R → R) (a b d u v : R) : Prop where
  exp : Exponential E
  ap : 0<a
  bp : 0<b
  dp : 0<d
  up : 0<u
  vp : 0<v
  eq : a*d=b
  first : a*pulse E u=shade E u
  other : b*pulse E v=1
  base : ∀ x,0<x → a*pulse E x≤shade E x
  bend : ∀ x,0<x → b*pulse E x≤1

theorem profile (hc : CompleteUnit R) (e : Exponential E) :
    ∃ a b d u v, Profile E a b d u v := by
  have n : Nice (shade E) := by
    have z : shade E=(fun x => 1-heat E 1 x) := by
      funext; unfold shade heat; rw [show ∀ t : R, -1*t= -t by intros; grind]
    rw [z]; exact (Nice.const 1).sub ((Pair.heat e).sec _)
  obtain ⟨a,u,ap,up,f,l⟩ := inversePeak hc e n (fun _ _ => le_refl _)
  obtain ⟨b,v,bp,vp,g,r⟩ := inversePeak hc e (.const 1)
    (by intro x _; unfold shade; have := e.pos (-x); grind)
  have z : b/a*a=b := denom ap
  have t : 0<b/a := by apply (mul_lt_mul_iff_of_pos_right ap).mp; grind
  exact ⟨a,b,b/a,u,v,e,ap,bp,t,up,vp,by grind,f,g,l,r⟩

#print axioms profile
end Switch.BM
