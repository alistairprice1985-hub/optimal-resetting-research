import BandDerivative
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Coexist Cr
namespace Band
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
open Short.Vol
variable {a b x y L K : R} {f g : R → R}

variable {r : R} {J : (R → R) → R} {H : (R → R) → R → R}

/-- Densities via their integral and tail operators. -/
structure Rules (L : R) (J : (R → R) → R) (H : (R → R) → R → R) : Prop where
  start : ∀ f, BV 1 f → J (fun t => low 0 t*f t)=0
  slope : ∀ f, BV 1 f → Short.D (fun x => J (fun t => low x t*f t)) (H f)
  total : ∀ f, BV 1 f → H f 0=J f
  endAt : ∀ f, BV 1 f → H f L=0

theorem plainRules (hc : CompleteUnit R) (hb : Coexist.Inside 1 b) (l : b ≤ L) :
    Rules L (fun f => I f b) (fun f => tail f b) := by
  refine ⟨?_,fun f p => greenD hc p hb,?_,?_⟩
  · intro f p
    have q := weighted p 0
    have w := integralAt hc q hb
    have u := integralAt hc q ⟨le_refl _,zero_le_one⟩
    have e := interval (s:=0) (t:=0) u w (le_refl _) hb.1 (by
      intro x i _
      unfold low
      rw [if_pos i]
      grind)
    have := u.zero
    grind
  · intro f p
    unfold tail low
    rw [if_pos hb.1,(integralAt hc p ⟨le_refl _,zero_le_one⟩).zero]
    grind
  intro f _
  have t : low L b=b := by unfold low; split <;> grind
  unfold tail
  rw [t]
  grind

theorem combine {A B : (R → R) → R} {U V : (R → R) → R → R}
    (k : R) (j : Rules L J H) (a : Rules L A U) (b : Rules L B V) :
    Rules L (fun f => J f+k*(A f-B f)) (fun f x => H f x+k*(U f x-V f x)) := by
  constructor
  · intro f p
    rw [j.start f p,a.start f p,b.start f p]
    grind
  · intro f p
    exact (j.slope f p).add (Short.Vol.scaled k ((a.slope f p).sub (b.slope f p)))
  · intro f p
    rw [j.total f p,a.total f p,b.total f p]
  intro f p
  rw [j.endAt f p,a.endAt f p,b.endAt f p]
  grind

/-- The spatial equation for a reflecting arm in integrated form.
F extends f past the physical segment. Its derivative at each point
is minus r times the integral of f against the remaining speed. -/
def Reflects (L : R) (J : (R → R) → R) (H : (R → R) → R → R) (r x : R) :=
  ∃ f F : R → R, BV 1 f ∧ J f=x ∧ F 0=1 ∧
    (∀ t, Coexist.Inside 1 t → F t=f t) ∧
    ∃ g, Short.D F g ∧ g 0= -r*x ∧ g L=0 ∧ ∀ t, 0 ≤ t → g t= -r*H f t

theorem reflectsIff (hc : CompleteUnit R) (p : Rules L J H) :
    Reflects L J H r x ↔ Load J r x := by
  constructor
  · rintro ⟨f,F,b,i,s,a,g,d,_,_,v⟩
    refine ⟨f,b,i,?_⟩
    intro t ht
    have e := sameD hc d ((Short.D.const 1).sub (Short.Vol.scaled r (p.slope f b)))
      (by simp only [scale]; rw [s,p.start _ b]; grind)
      (by intro z hz; unfold scale; rw [v z hz.1]; grind) t ht
    simp only [scale] at e
    rw [←a t ht]
    grind
  rintro ⟨f,b,i,e⟩
  let G := fun t => 1-r*J (fun u => low t u*f u)
  have d : Short.D G (fun t => -r*H f t) := by
    apply ((Short.D.const 1).sub (Short.Vol.scaled r (p.slope f b))).eq
    intro t _
    unfold scale
    grind
  refine ⟨f,G,b,i,?_,?_,_,d,?_,?_,fun _ _ => rfl⟩
  · unfold G; rw [p.start f b]; grind
  · intro t ht; have := e _ ht; unfold G; grind
  · rw [p.total f b,i]
  rw [p.endAt f b]
  grind

#print axioms reflectsIff
end Band
