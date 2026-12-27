import ContrastSelect
import ContrastTriangle
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Short.Taylor Moments
namespace Contrast
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v w A B C H K L M N P Q S T V W X Y Z δ α β γ ε ρ σ p q : R}
variable {E f g : R → R} {j k i n : Nat} {F G U V₀ : Nat → R} {m : Nat → R → R}
open YLow Short.RI Short.Vol Prism.JunctionLink
variable {w₀ w₁ w₂:R → R} {hc:CompleteUnit R} {M₀: R → Jet R}
open Correct
variable {X₀ Y₀:Nat → R → R} {U₀ V₁:Nat → Nat → R → R}

structure Sample (hc:CompleteUnit R) (K L:R) where
  b:R
  c:R
  x:R
  y:R
  a:R
  d:R
  e:R
  u:R
  v:R
  w:R
  w₀:R → R
  w₁:R → R
  w₂:R → R
  m:Nat → R → R
  g:Arbor.Medium w₀ w₁ w₂ b c x y K
  xL:x≤L
  yL:y≤L
  table:Ident m (g.meanTable hc 0)
  bad:Triangle m a d e u v w

namespace Sample
def vec (s:Sample hc K L) : Nat → R
  | 0=>s.b
  | 1=>s.c
  | 2=>s.x
  | 3=>s.y
  | 4=>s.a
  | 5=>s.d
  | 6=>s.e
  | 7=>s.u
  | 8=>s.v
  | _=>s.w

theorem bounded (s:Sample hc K L) (i:Nat) : 0≤s.vec i ∧ s.vec i≤384+L := by
  obtain ⟨b,c,l,x,y⟩ := s.g.lengths
  obtain ⟨p,j,k,t,h,q,r,v,_⟩ := s.bad
  have := s.xL;have := s.yL
  unfold vec;split <;> grind

variable {J:Nat → R} {s:∀i,Sample hc (J i) L}
theorem lost (o:∀k,Across (fun i=>(s i).m k) (m k))
    (a:Lim (fun i=>(s i).a) x) (d:Lim (fun i=>(s i).d) y) (e:Lim (fun i=>(s i).e) z)
    (l:Lim (fun i=>(s i).u) u) (h:Lim (fun i=>(s i).v) v) (p:Lim (fun i=>(s i).w) w) :
    Triangle m x y z u v w := by
  have xp (i:Nat) := (s i).bad.xp
  have up (i:Nat) := le_trans (xp i) (s i).bad.xu
  have dp (i:Nat) := le_trans (up i) (s i).bad.uy
  have vp (i:Nat) := le_trans (dp i) (s i).bad.yv
  have ep (i:Nat) := le_trans (vp i) (s i).bad.vz
  have wp (i:Nat) := le_trans (up i) (s i).bad.uw
  exact ⟨a.nn xp,a.le l (.all (fun i=>(s i).bad.xu)),l.le d (.all (fun i=>(s i).bad.uy)),
    d.le h (.all (fun i=>(s i).bad.yv)),h.le e (.all (fun i=>(s i).bad.vz)),
    l.le p (.all (fun i=>(s i).bad.uw)),p.le h (.all (fun i=>(s i).bad.wv)),
    e.le (.const _) (.all (fun i=>(s i).bad.zb)),
    vanishLim (o 1) a xp (fun i=>(s i).bad.hx),vanishLim (o 1) d dp (fun i=>(s i).bad.hy),
    vanishLim (o 1) e ep (fun i=>(s i).bad.hz),vanishLim (o 2) l up (fun i=>(s i).bad.hu),
    vanishLim (o 2) h vp (fun i=>(s i).bad.hv),vanishLim (o 3) p wp (fun i=>(s i).bad.hw)⟩

theorem impossible (hc:CompleteUnit R) (e:Switch.BM.Exponential E) (k:Lim J 1)
    (s:∀i,Sample hc (J i) L) (A:Nat → R)
    (v:∀j,j<10 → Lim (fun i=>(s i).vec j) (A j)) : False := by
  have b := (v 0 (by decide)).nn (fun i=>(s i).g.lengths.1)
  have c := (v 1 (by decide)).nn (fun i=>le_of_lt (s i).g.lengths.2.1)
  have x := (v 2 (by decide)).nn (fun i=>(s i).g.lengths.2.2.2.1)
  have y := (v 3 (by decide)).nn (fun i=>(s i).g.lengths.2.2.2.2)
  have z := (v 0 (by decide)).add (v 1 (by decide))
  have u : A 0+A 1=1 := by
    apply le_antisymm
    · exact z.le (.const _) (.all (by intro i;change (s i).b+(s i).c≤1;rw [(s i).g.lengths.2.2.1];exact le_refl _))
    exact (Lim.const 1).le z (.all (by intro i;change 1≤(s i).b+(s i).c;rw [(s i).g.lengths.2.2.1];exact le_refl _))
  obtain ⟨_,_,_,g,X,Y,p⟩ := edge hc e b c u x y
  let P := fun i=>build hc e (s i).g
  let H := fun i=>Classical.choose_spec (P i)
  have q := fun i=>Classical.choose_spec (H i)
  obtain ⟨m,o,w⟩ := continuous hc e (I:=fun i=>(s i).b) (J:=fun i=>(s i).c)
    (F:=fun i=>(s i).x) (G:=fun i=>(s i).y)
    q k (v 0 (by decide)) (v 1 (by decide)) (v 2 (by decide)) (v 3 (by decide)) p (fun i=>(s i).table)
  exact (lost (s:=s) w (v 4 (by decide)) (v 5 (by decide)) (v 6 (by decide))
    (v 7 (by decide)) (v 8 (by decide)) (v 9 (by decide))).fail (unitReport g o)
end Sample
end Contrast
