import BandShoot
import VolBounded
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Coexist Cr
namespace Band
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {T : Type} {l : Law T R (fun _ => True)} {X : T → R}
variable {m a b x y d : R} {f g h : T → R}
noncomputable def rect (x y : R) := y-low x y
noncomputable def cap (n : Nat) (X : T → R) (t : T) := 2*(2-X t)^n
noncomputable def shoot (l : Law T R (fun _ => True)) (X : T → R) (a : R) (f : T → R) :=
  fun t => 1+l.I (fun s => a*(rect (X t) (X s)*f s))

theorem rectPos (x y : R) : 0 ≤ rect x y := by unfold rect low; split <;> grind

theorem point {n : Nat} (ha : 0 ≤ a) (hn : 4*a ≤ (n:R)+1) (x y : R)
    (hx : Inside 1 x) (hy : Inside 1 y) {v : R} (hv : v ≤ 2*(2-y)^n) :
    a*(rect x y*v) ≤ (2-x)^n := by
  have p := rectPos x y
  have q := High.pow_nn (show 0 ≤ 2-x by have := hx.2; grind) n
  have t := mul_le_mul_of_nonneg_right hn q
  have u := mul_le_mul_of_nonneg_left (bandPowerGap hx hy n) ha
  have k := mul_le_mul_of_nonneg_left hv (mul_nonneg ha p)
  have g : 0 < (n:R)+1 := by have := Moments.cast_nn (R:=R) n; grind
  have h := mul_le_mul_of_nonneg_left k (le_of_lt g)
  apply YLow.cancel g
  unfold rect at *
  grind

namespace Space
variable (p : Space l X)
include p

theorem rectOk (x a : R) (u : l.ok f) :
    l.ok (fun t => a*(rect x (X t)*f t)) :=
  l.mul _ _ (l.constant _) (l.mul _ _
    (subOk (p.inc X (fun _ _ h => h)) (p.kernel x)) u)

theorem terminal (hc : CompleteUnit R) (ha : 0 ≤ a) :
    ∃ f, l.ok f ∧ (∀ t, 0 ≤ f t) ∧ ∀ t, f t=shoot l X a f t := by
  obtain ⟨n,b,_⟩ := DiskProof.stepCount hc (zero_lt_one (R:=R)) (show 0 < 1+4*a by grind)
  have hn : 4*a ≤ (n:R)+1 := by grind
  have one (t : T) : 1 ≤ (2-X t)^n := by
    have j := High.pow_mono (show 1 ≤ 2-X t by have := (p.unit t).2; grind) (Nat.zero_le n)
    rwa [Semiring.pow_zero] at j
  have z (t : T) : 0 ≤ cap n X t := by unfold cap; have := one t; grind
  have good (f) (e : Range X (cap n X) f) : Range X (cap n X) (shoot l X a f) := by
    have u := p.dec e.1
    constructor
    · intro t s h
      have := l.mono _ _ (p.rectOk (X s) a u) (p.rectOk (X t) a u) (by
        intro i _
        apply mul_le_mul_of_nonneg_left _ ha
        apply mul_le_mul_of_nonneg_right _ (e.2 i).1
        have := lowInc h (le_refl (X i))
        unfold rect
        grind)
      unfold shoot
      grind
    intro t
    have := l.bounds (p.rectOk (X t) a u) (a:=0) (b:=(2-X t)^n)
      (fun i _ => ⟨mul_nonneg ha (mul_nonneg (rectPos _ _) (e.2 i).1),
        point ha hn _ _ (p.unit t) (p.unit i) (e.2 i).2⟩)
    have := one t
    unfold shoot cap
    grind
  have mono (f g) (e : Range X (cap n X) f) (q : Range X (cap n X) g)
      (lfg : ∀ t, f t ≤ g t) (t : T) : shoot l X a f t ≤ shoot l X a g t := by
    have := l.mono _ _ (p.rectOk (X t) a (p.dec e.1)) (p.rectOk (X t) a (p.dec q.1))
      (fun i _ => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (lfg i) (rectPos _ _)) ha)
    unfold shoot
    grind
  obtain ⟨f,s,e⟩ := antiFixed hc z good mono
  exact ⟨_,p.dec s.1,fun t => (s.2 t).1,e⟩

theorem solve (hc : CompleteUnit R) (ha : 0 ≤ a) :
    ∃ f, l.ok f ∧ (∀ t, Inside 1 (f t)) ∧
      ∀ t, f t+a*l.I (fun s => low (X t) (X s)*f s)=1 := by
  obtain ⟨u,o,i,j⟩ := p.terminal hc ha
  have v := p.inc X (fun _ _ h => h)
  let C := 1+a*l.I (fun t => X t*u t)
  have cp : 0 < C := by
    have h := l.mono _ _ (l.constant 0) (l.mul _ _ v o) (fun t _ =>
      mul_nonneg (p.unit t).1 (i t))
    rw [l.value] at h
    have := mul_nonneg ha h
    unfold C
    grind
  have id (t : T) : u t+a*l.I (fun s => low (X t) (X s)*u s)=C := by
    have z := j t
    unfold shoot at z
    have e : (fun s => rect (X t) (X s)*u s)=
        (fun s => X s*u s-low (X t) (X s)*u s) := by funext s; unfold rect; grind
    rw [l.factor a (fun s => rect (X t) (X s)*u s) (l.mul _ _ (subOk v (p.kernel (X t))) o),e,
      minus (l.mul _ _ v o) (l.mul _ _ (p.kernel _) o)] at z
    unfold C
    grind
  have cc := Field.inv_mul_cancel (a:=C) (by grind)
  have cin := le_of_lt (inv_pos_iff.mpr cp)
  refine ⟨_,l.mul _ _ (l.constant C⁻¹) o,?_,?_⟩
  · intro t
    have h := l.mono _ _ (l.constant 0) (l.mul _ _ (p.kernel (X t)) o) (fun s _ =>
      mul_nonneg (low_spec (p.unit t).1 (p.unit s).1 (p.unit s).1 (p.unit s).2).nonnegative (i s))
    rw [l.value] at h
    have := mul_nonneg ha h
    have q := id t
    have := mul_le_mul_of_nonneg_left (show u t ≤ C by grind) cin
    exact ⟨mul_nonneg cin (i t),by grind⟩
  intro t
  rw [show (fun s => low (X t) (X s)*(C⁻¹*u s))=(fun s => C⁻¹*(low (X t) (X s)*u s))
    by funext s; grind,l.factor _ _ (l.mul _ _ (p.kernel _) o)]
  have := congrArg (fun x => C⁻¹*x) (id t)
  dsimp only at this
  grind

#print axioms solve
end Space
end Band
