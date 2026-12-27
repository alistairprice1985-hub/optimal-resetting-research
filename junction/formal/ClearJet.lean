import VariationEndpoint
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Short.Taylor Moments
namespace Clear
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z X L r p t m : R} {k n i : Nat} {E F f : R → R}


variable {u v : Nat → R} {A B : R → R}

theorem zeroDiff (d : D F f) (u : ∀ x,0≤x → F x=0) (l : 0≤x) : f x≤0 := by
  by_cases t : f x≤0
  · exact t
  obtain ⟨s,h,w,b,k⟩ := d.jet x l
  obtain ⟨δ,p,i⟩ := keepsign (show 0<f x by grind) (le_refl _) zero_le_one b
  obtain ⟨a,r,e,g⟩ := smaller h p
  have z := mul_pos r (i a (by grind) g)
  have v := k a (by grind) e (by grind)
  rw [u _ (by grind),u _ l] at v
  grind

theorem agreeD {U V : R → R} (a : D F f) (b : D U V)
    (h : ∀ x,0≤x → F x=U x) (x : R) (l : 0≤x) : f x=V x := by
  have i := zeroDiff (a.sub b) (by intro t p; have := h t p; grind) l
  have j := zeroDiff (b.sub a) (by intro t p; have := h t p; grind) l
  grind

variable {w q : Nat → R} {H : R → R} {X₁ Y₁ T : Nat → R → R}

theorem baseAll (s : Variation.Series u v w X₁ Y₁) (o : Variation.Data u v w q A H B f)
    (all : ∀ x,0≤x → A x-H x=f x*B x) (x : R) (p : 0≤x) :
    X₁ 0 x=f x*Y₁ 0 x := by
  obtain ⟨U,V,j,g,rfl⟩ := s.src
  have unique {r s : R} {a : Nat→R} (h : High.Sum a r) (k : High.Sum a s) : r=s :=
    le_antisymm (h.2 _ k.1) (k.2 _ h.1)
  have a : U 0 x=A x := unique (j 0 x p) (o.ra x p)
  have c : V 0 x=H x := unique (g 0 x p) (o.rc x p)
  have b : Y₁ 0 x=B x := unique (s.den 0 x p) (o.rb x p)
  dsimp only
  rw [a,c,b,all _ p]

/-- Ordinary right derivatives through the requested order. -/
def Flat (f : R → R) (k : Nat) :=
  ∃ T : Nat → R → R, (∀ t,0≤t → f t=T 0 t) ∧ ∀ i,i<k → D (T i) (T (i+1)) ∧ T (i+1) 0=0

theorem flatD (hc : CompleteUnit R) (o : Variation.Data u v w q A H B f)
    (all : ∀ x,0≤x → A x-H x=f x*B x) (h : Flat f k) :
    ∀ i, i<k → q i=q (i+1) := by
  obtain ⟨X,Y,s⟩ := Variation.source hc o
  obtain ⟨T,p,d⟩ := h
  have t := s.smooth o hc
  have l (i) (e : X i 0=T 0 0*Y i 0) : q i=T 0 0 := by
    have u := (s.origin o i).symm.trans e
    have y := t.pos i 0 (le_refl _)
    exact le_antisymm ((mul_le_mul_iff_of_pos_right y).mp (by grind))
      ((mul_le_mul_iff_of_pos_right y).mp (by grind))
  have e (r : R) (hr : 0≤r) : X 0 r=T 0 r*Y 0 r := by
    rw [baseAll s o all r hr,p r hr]
  have v₀ := l 0 (e 0 (le_refl _))
  intro i hi
  obtain ⟨d₀,z₁⟩ := d 0 (by omega)
  have e₁ := agreeD (t.num 0) (d₀.mul (t.den 0)) e
  have v₁ := l 1 (by have := e₁ 0 (le_refl _); grind)
  by_cases i₀ : i=0
  · subst i; exact v₀.trans v₁.symm
  obtain ⟨d₁,z₂⟩ := d 1 (by omega)
  have e₂ := agreeD (t.num 1) ((d₁.mul (t.den 0)).add (d₀.mul (t.den 1))) e₁
  have v₂ := l 2 (by have := e₂ 0 (le_refl _); grind)
  by_cases i₁ : i=1
  · subst i; exact v₁.trans v₂.symm
  obtain ⟨d₂,z₃⟩ := d 2 (by omega)
  have e₃ := agreeD (t.num 2)
    (((d₂.mul (t.den 0)).add (d₁.mul (t.den 1))).add
      ((d₁.mul (t.den 1)).add (d₀.mul (t.den 2)))) e₂
  have v₃ := l 3 (by have := e₃ 0 (le_refl _); grind)
  have j : q 2<q 3 := o.pattern 1 (by omega) (by grind)
  grind
#print axioms flatD
end Clear

