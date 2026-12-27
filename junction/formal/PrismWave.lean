import PrismReal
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

/-- Positive solution with fixed initial data independent of rate. -/
structure Wave (L s : R) (ρ : R → R) (a b : R) (F f : R → R) : Prop where
  ode : Hom L s ρ F f
  value : F 0=a
  slope : f 0=b
  sign : Nonneg L F

structure Shoot (L : R) (ρ : R → R) (a b : R) (U : R → Jet R) : Prop where
  len : 0<L
  speed : Density L ρ
  data : 0≤a
  curve : JetCurve U
  pos : ∀ s,0<s → 0<(U s).v
  wave : ∀ s,0<s → ∃ F f,Wave L s ρ a b F f ∧ F L=(U s).v

theorem Frame.launch (p : Frame L ρ T φ) (hc : CompleteUnit R) (l : 0<L) :
    Shoot L ρ 1 0 (fun t => (T t).C) ∧ Shoot L ρ 0 1 (fun t => (T t).S) := by
  have v (s : R) (hs : 0<s) := (p.basis s hs).positive hc p.density l hs
  constructor
  · refine ⟨l,p.density,zero_le_one,p.C hc,fun _ hs => (v _ hs).1,?_⟩
    intro t ht
    obtain ⟨F,f,i,j,k,u,_⟩ := (p.basis t ht).first
    exact ⟨F,f,⟨i,j,k,i.nonnegative hc p.density l ht (by rw [j]; exact zero_le_one)
      (by rw [u]; exact le_of_lt (v _ ht).1)⟩,u⟩
  refine ⟨l,p.density,le_refl _,p.S hc,fun _ hs => (v _ hs).2,?_⟩
  intro t ht
  obtain ⟨F,f,i,j,k,u,_⟩ := (p.basis t ht).second
  exact ⟨F,f,⟨i,j,k,i.nonnegative hc p.density l ht (by rw [j]; exact le_refl _)
    (by rw [u]; exact le_of_lt (v _ ht).2)⟩,u⟩

structure Back (L s : R) (ρ : R → R) (G g : R → R) : Prop where
  ode : Hom L s ρ G g
  value : G L=0
  slope : g L= -1
  sign : Nonneg L G

theorem backward (hc : CompleteUnit R) (l : 0<L) (p : Density L ρ) (hs : 0<s) :
    ∃ G g,Back L s ρ G g := by
  obtain ⟨m,w⟩ := Arbor.basis hc (le_of_lt l) (revDensity p) hs
  obtain ⟨F,f,v,j,k,z,_⟩ := w.second
  have i := v.nonnegative hc (revDensity p) l hs (by rw [j]; exact le_refl _)
    (by rw [z]; exact w.signs.2.1)
  have b := reverseEdge (v.edge hc)
  rw [show rev L (rev L ρ)=ρ by funext x; unfold rev; rw [show L-(L-x)=x by grind]] at b
  refine ⟨_,_,b,?_,?_,?_⟩
  · unfold rev; rw [show L-L=0 by grind,j]
  · unfold rev; rw [show L-L=0 by grind,k]
  rintro x ⟨u,h⟩
  exact i _ ⟨show 0≤L-x by grind,by grind⟩

def wr (F f G g : R → R) := fun x => f x*G x-F x*g x

theorem cross (hc : CompleteUnit R) (p : Hom L s ρ F f) (q : Hom L t ρ G g) :
    Pr L (wr F f G g) (fun x => (s-t)*ρ x*F x*G x) := by
  have v := (p.deriv.product q.value hc).minus (p.value.product q.deriv hc) hc
  rw [show (fun x => flux f G (fun x => s*ρ x*F x) g x-
      flux F g f (fun x => t*ρ x*G x) x)=(fun x => (s-t)*ρ x*F x*G x)
    by funext x; unfold flux; grind] at v
  exact v

theorem invariant (hc : CompleteUnit R) (p : Wave L s ρ a b F f)
    (q : Back L s ρ G g) (i : Inside L x) : wr F f G g x=F L := by
  have z := cross hc p.ode q.ode
  have u := down z hc i.1 i.2 (le_refl _) (a:=0) (by intros; grind)
  have v := up z hc i.1 i.2 (le_refl _) (a:=0) (by intros; grind)
  have t : wr F f G g L=F L := by unfold wr; rw [q.value,q.slope]; grind
  grind

end Prism
