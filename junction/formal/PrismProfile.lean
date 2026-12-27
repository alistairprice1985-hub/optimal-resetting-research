import PrismTrace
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

variable {T T₁ T₂ : R → High.Block R} {φ φ₁ φ₂ : R → R}

structure Profile (U : R → Jet R) : Prop where
  sign : ∀ r,0<r → 0≤(U r).v
  zero : ∀ r t,0<r → 0<t → (U r).v=0 → (U t).v=0
  mono : ∀ r t,0<r → r≤t → (U r).v≤(U t).v
  trace : ∀ r s t,0<r → r≤s → s≤t →
    (U r).v*((U t).v-(U s).v)≤(t-s)*(U t).v*(U r).d

theorem Shoot.profile (p : Shoot L ρ a b U) (hc : CompleteUnit R) : Profile U := by
  refine ⟨fun _ t => le_of_lt (p.pos _ t),fun _ _ t _ w => False.elim (by
      have := p.pos _ t; grind),?_,fun _ _ _ => p.trace hc⟩
  intro r t hr h
  obtain ⟨F,f,q,i⟩ := p.wave r hr
  obtain ⟨G,g,u,j⟩ := p.wave t (lt_of_lt_of_le hr h)
  rw [←i,←j]
  exact q.increase u hc p.speed hr h (endpoint (le_of_lt p.len))

theorem Profile.fixed (h : 0≤x) (q : ∀ r,0<r → U r=⟨x,0,0⟩) : Profile U := by
  refine ⟨fun r a => by rw [q r a]; exact h,?_,?_,?_⟩
  · intro r t a b
    rw [q r a,q t b]
    exact fun i => i
  · intro r t a b; rw [q r a,q t (lt_of_lt_of_le a b)]; exact le_refl _
  intro r s t a b c
  rw [q r a,q s (lt_of_lt_of_le a b),q t (lt_of_lt_of_le a (le_trans b c))]
  dsimp only; grind

theorem Frame.profiles (p : Frame L ρ T φ) (hc : CompleteUnit R) :
    Profile (fun s => (T s).C) ∧ Profile (fun s => (T s).S) := by
  by_cases e : L=0
  · exact ⟨Profile.fixed zero_le_one (fun s a => by rw [(p.point e s a).2]; rfl),
      Profile.fixed (le_refl 0) (fun s a => by rw [(p.point e s a).2]; rfl)⟩
  obtain ⟨a,b⟩ := p.launch hc (by have := p.length; grind)
  exact ⟨a.profile hc,b.profile hc⟩

theorem prodTrace {u v w U V W i j : R}
    (p : 0≤u) (q : 0≤U) (a : u≤v) (b : v≤w) (c : U≤V) (d : V≤W)
    (h : u*(w-v)≤x*w*i) (k : U*(W-V)≤x*W*j) :
    u*U*(w*W-v*V)≤x*(w*W)*(i*U+u*j) := by
  have y := mul_le_mul_of_nonneg_left h (mul_nonneg q (le_trans q (le_trans c d)))
  have z := mul_le_mul_of_nonneg_left k (mul_nonneg p (le_trans p (le_trans a b)))
  have := mul_nonneg (mul_nonneg p q)
    (mul_nonneg (show 0≤w-v by grind) (show 0≤W-V by grind))
  grind

theorem Profile.mul (p : Profile U) (q : Profile V) : Profile (fun s => times (U s) (V s)) := by
  refine ⟨fun _ h => mul_nonneg (p.sign _ h) (q.sign _ h),?_,?_,?_⟩
  · intro r t a b z
    simp only [times] at z ⊢
    by_cases e : (U r).v=0
    · rw [p.zero _ _ a b e]; grind
    have y : (V r).v=0 := by
      by_cases w : 0<(V r).v
      · have := mul_pos (show 0<(U r).v by have := p.sign r a; grind) w
        grind
      have := q.sign r a; grind
    rw [q.zero _ _ a b y]; grind
  · intro r t a b
    exact YLow.product (p.sign r a) (q.sign r a) (p.mono _ _ a b) (q.mono _ _ a b)
  intro r s t a b c
  have y := lt_of_lt_of_le a b
  exact prodTrace (p.sign _ a) (q.sign _ a) (p.mono _ _ a b) (p.mono _ _ y c)
    (q.mono _ _ a b) (q.mono _ _ y c) (p.trace _ _ _ a b c) (q.trace _ _ _ a b c)

end Prism
