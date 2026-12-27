import OpticRun
import OpticPlan
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Bridge
namespace Optical
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y : R} {n k j i : Nat}
  {p q : Nat → R} {u v z U V W : C R}
structure Tile (R : Type) where
  len : R
  σ : R → R
  b : R → R
  ρ : R → R

def width : List (Tile R) → R
  | [] => 0
  | t::ts => t.len+width ts

def Layout (f : Stage R) (l a t b : R) : List (Tile R) → Prop
  | [] => l=t ∧ a=b
  | j::js => Profile j.len j.σ j.b j.ρ ∧
    (1+f.coeff)*l=(1-f.coeff)*j.b 0 ∧ (1+f.coeff)*a=(1-f.coeff)*j.ρ 0 ∧
    Layout f.next (j.b j.len) (j.ρ j.len) t b js

def Signal (z W : C R) (u v A B : C R) : List (Tile R) → Prop
  | [] => u=A ∧ v=B
  | j::js => ∃ F G T : R → C R,
      CP j.len F (fun t => real 0-G t) ∧
      CP j.len G (fun t => real (j.σ t^2)*(real 1-z*z)*F t) ∧
      CP j.len T (fun t => real (2*j.σ t)*z*T t) ∧
      T 0=W ∧ T j.len=real 1 ∧ F 0=u ∧ G 0=v ∧
      Signal z W (F j.len) (G j.len) A B js
variable {Z : C R} {f : Stage R} {js : List (Tile R)}
theorem Layout.run (p : Layout f l a t b js) (q : Signal z W u v U V js)
    (e : Matched z t U (real b*V) Z) :
    Run f z W Z js.length l a u v := by
  induction js generalizing f l a u v with
  | nil =>
    rw [Layout] at p
    rw [Signal] at q
    rw [p.1,p.2,q.1,q.2]
    exact e
  | cons j js ih =>
    rw [Layout] at p
    rw [Signal] at q
    obtain ⟨F,G,T,i,h,d,u0,uL,fi,gi,m⟩ := q
    rw [List.length_cons,Run]
    exact ⟨j.len,j.σ,j.b,j.ρ,F,G,T,p.1,p.2.1,p.2.2.1,i,h,d,u0,uL,fi,gi,ih p.2.2.2 m⟩

def Range (js : List (Tile R)) (A B : R) :=
  ∀ j ∈ js, ∀ t : R,0≤t → t≤j.len → A≤2*j.σ t ∧ j.σ t≤4*B
#print axioms Layout.run
end Optical
