import SwitchBMProfile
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


structure Row (R : Type) where
  key : Nat
  cost : R
  amp : R
  site : R
  lo : R
  hi : R
  err : R

variable {j i : Row R} {L T : R}

structure Home (E : R → R) (a ε L T : R) : Prop where
  low : 0<L
  lt : L<T
  small : ∀ x,0<x → x≤L ∨ T≤x → arm E a 1 x≤ε
  center : ∃ x,L<x ∧ x<T ∧ arm E a 1 x=1
  upper : ∀ x, 0<x → arm E a 1 x≤1
  late : ∀ x,T≤x → 1≤(1+ε)*shade E x

structure Sound (E : R → R) (b d : R) (j : Row R) : Prop where
  positive : 0<j.cost
  slope : 0<j.amp
  size : 4*j.amp≤1
  near : 0<j.site
  far : j.site<1
  low : 0<j.lo
  lt : j.lo<j.hi
  budget : 0<j.err
  small : ∀ x,0<x → x≤j.lo ∨ j.hi≤x → arm E b j.site x≤j.err
  center : ∃ x,j.lo<x ∧ x<j.hi ∧ 1≤arm E b j.site x
  upper : ∀ x,0<x → arm E b j.site x*shade E x≤1
  bound : ∀ x,0<x → shadow E d j.site x≤j.err

theorem home (h : Profile E a b d u₀ v₀) (p : 0<ε) : ∃ L T, Home E a ε L T := by
  obtain ⟨l,lp,k,q⟩ := tiny p (show 0<2*a by have := h.ap; grind)
  obtain ⟨L,i,u,g⟩ := smaller lp h.up
  obtain ⟨v,w,f⟩ := armHigh h.exp h.ap (zero_lt_one (R:=R)) p
  obtain ⟨t,_,z⟩ := shadeLarge h.exp p
  obtain ⟨r,y,n⟩ := large v t
  obtain ⟨T,m,j⟩ := large r u₀
  refine ⟨L,T,i,by grind,?_,⟨u₀,g,j,?_⟩,?_,fun x d => z x (by grind)⟩
  · intro x xp e
    rcases e with e|e
    · have := armLow h.exp h.ap (zero_lt_one (R:=R)) xp
      have := mul_le_mul_of_nonneg_left (show 1+x≤2 by grind) (le_of_lt (mul_pos h.ap xp))
      have := mul_lt_mul_of_pos_left (show x<l by grind) h.ap
      grind
    exact f x (by grind)
  · have b0 := armEq h.exp a 1 h.up
    rw [show 1*u₀=u₀ by grind,h.first] at b0
    have t0 : shade E u₀≠0 := by have := shadePos h.exp h.up; grind
    grind
  intro x xp
  apply (mul_le_mul_iff_of_pos_right (shadePos h.exp xp)).mp
  rw [armEq h.exp _ _ xp,show 1*x=x by grind]
  have := h.base x xp; grind

theorem put (h : Profile E a b d u₀ v₀) (p : 0<ε) (t : 0<T) (m : 0<r)
    (k : Nat) (cp : 0<c) (sp : 0<s) (sz : 4*s≤1) :
    ∃ j : Row R, Sound E b d j ∧ j.key=k ∧ j.cost=c ∧ j.amp=s ∧ j.err=ε ∧
      j.lo=T ∧ j.site<r := by
  obtain ⟨w,i,_,f⟩ := tiny p (mul_pos (mul_pos h.bp t) (show 0<1+T by grind))
  obtain ⟨z,l,_,g⟩ := tiny p h.dp
  obtain ⟨q,j,j1,u⟩ := tiny h.vp t
  obtain ⟨v,vp,b₁,b₂⟩ := smaller i l
  obtain ⟨a',ap,c₁,c₂⟩ := smaller j m
  obtain ⟨y,yp,d₁,d₂⟩ := smaller vp ap
  obtain ⟨U,_,e⟩ := armHigh h.exp h.bp yp p
  have w0 := mul_lt_mul_of_pos_left (show y<q by grind) t
  have z0 : v₀/y*y=v₀ := denom yp
  have a0 : T<v₀/y := by apply (mul_lt_mul_iff_of_pos_right yp).mp; grind
  obtain ⟨V,b0,b1⟩ := large U (v₀/y)
  have y1 : y<1 := by grind
  refine ⟨⟨k,c,s,y,T,V,ε⟩,⟨cp,sp,sz,yp,y1,t,by dsimp; grind,p,?_,?_,?_,?_⟩,
    rfl,rfl,rfl,rfl,rfl,by dsimp; grind⟩
  · intro x xp e'
    dsimp only at e' ⊢
    rcases e' with h0|h0
    · have r0 := armLow h.exp h.bp yp xp
      have a1 := mul_pos h.bp yp
      have b1 := mul_pos a1 yp
      have := mul_le_mul_of_nonneg_left (show 1+x≤1+T by grind) (le_of_lt (mul_pos b1 xp))
      have := mul_le_mul_of_nonneg_left h0 (le_of_lt (mul_pos b1 (show 0<1+T by grind)))
      have := mul_lt_mul_of_pos_left y1 (mul_pos (mul_pos a1 t) (show 0<1+T by grind))
      have := mul_lt_mul_of_pos_left (show y<w by grind) (mul_pos (mul_pos h.bp t) (show 0<1+T by grind))
      grind
    exact e x (by grind)
  · refine ⟨v₀/y,a0,b1,?_⟩
    have x0 := lt_trans t a0
    apply (mul_le_mul_iff_of_pos_right (shadePos h.exp x0)).mp
    dsimp only
    rw [armEq h.exp _ _ x0,show y*(v₀/y)=v₀ by grind,h.other]
    unfold shade; have := h.exp.pos (-(v₀/y)); grind
  · intro x xp; dsimp only; rw [armEq h.exp _ _ xp]; exact h.bend _ (mul_pos yp xp)
  intro x xp
  exact le_trans (shadowBound h.exp h.dp yp (le_of_lt y1) xp).2
    (by have := mul_lt_mul_of_pos_left (show y<z by grind) h.dp; dsimp; grind)

#print axioms put
end Switch.BM
