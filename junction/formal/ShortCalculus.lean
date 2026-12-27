import Short
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper
namespace Short
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r K L m : R} {F P S V W B x y : Jet R}

variable {f g u v : R → R} {a b : R}

/-- Derivatives on [0,∞), using an extension to (-1,∞) in the shifted
coordinate. One can use the tangent line on the negative portion. -/
def D (f g : R → R) := ∃ F G, Der F G ∧
  ∀ x, 0 ≤ x → F (x+1)=f x ∧ G (x+1)=g x

theorem D.const (c : R) : D (fun _ => c) (fun _ => 0) :=
  ⟨_,_,Der.const c,by intros; exact ⟨rfl,rfl⟩⟩

theorem D.id : D (fun x : R => x) (fun _ => 1) :=
  ⟨_,_,Der.id.sub (Der.const 1),by intros; dsimp only; grind⟩

theorem D.eq (d : D f g) (h : ∀ x, 0 ≤ x → g x=v x) : D f v := by
  obtain ⟨F,G,d,k⟩ := d
  exact ⟨F,G,d,fun x l => ⟨(k x l).1,(k x l).2.trans (h x l)⟩⟩

theorem D.add (d : D f g) (e : D u v) :
    D (fun x => f x+u x) (fun x => g x+v x) := by
  obtain ⟨F,G,d,k⟩ := d
  obtain ⟨U,V,e,l⟩ := e
  refine ⟨_,_,d.add e,?_⟩
  intro x a
  dsimp only
  rw [(k x a).1,(k x a).2,(l x a).1,(l x a).2]
  exact ⟨rfl,rfl⟩

theorem D.sub (d : D f g) (e : D u v) :
    D (fun x => f x-u x) (fun x => g x-v x) := by
  obtain ⟨F,G,d,k⟩ := d
  obtain ⟨U,V,e,l⟩ := e
  refine ⟨_,_,d.sub e,?_⟩
  intro x a
  dsimp only
  rw [(k x a).1,(k x a).2,(l x a).1,(l x a).2]
  exact ⟨rfl,rfl⟩

theorem D.mul (d : D f g) (e : D u v) :
    D (fun x => f x*u x) (fun x => g x*u x+f x*v x) := by
  obtain ⟨F,G,d,k⟩ := d
  obtain ⟨U,V,e,l⟩ := e
  refine ⟨_,_,d.mul e,?_⟩
  intro x a
  dsimp only
  rw [(k x a).1,(k x a).2,(l x a).1,(l x a).2]
  exact ⟨rfl,rfl⟩

theorem D.jet (d : D f g) (x : R) (hx : 0 ≤ x) :
    ∃ s : R, 0 < s ∧ ∃ w : Fn R, Bdd w ∧ ∀ h, -s < h → h < s → 0 ≤ x+h →
    f (x+h)= f x + h*(g x+h*w 0 h) := by
  obtain ⟨F,G,d,k⟩ := d
  obtain ⟨s,t,w,b,p⟩ := d (x+1) (by grind)
  refine ⟨s,t,w,b,?_⟩
  intro h l u a
  rw [←(k (x+h) a).1,show x+h+1=x+1+h by grind,p h l u,(k x hx).1,(k x hx).2]

theorem D.minimum (d : D f g) (hc : CompleteUnit R) (l : 0 ≤ a) (h : a < b) :
    ∃ x, a ≤ x ∧ x ≤ b ∧ ∀ y, a ≤ y → y ≤ b → f x ≤ f y := by
  obtain ⟨F,G,d,k⟩ := d
  obtain ⟨z,i,j,lo⟩ := d.minimum hc (show 0 < a+1 by grind) (show a+1 < b+1 by grind)
  refine ⟨z-1,by grind,by grind,?_⟩
  intro y yl yu
  have p := lo (y+1) (by grind) (by grind)
  rw [←(k (z-1) (by grind)).1,show z-1+1=z by grind,←(k y (by grind)).1]
  exact p

theorem D.rolle (d : D f g) (hc : CompleteUnit R) (l : 0 ≤ a) (h : a < b)
    (e : f a = f b) : ∃ x, a < x ∧ x < b ∧ g x=0 := by
  obtain ⟨F,G,d,k⟩ := d.sub (D.const (f b))
  obtain ⟨z,i,j,q⟩ := d.rolle hc (show 0 < a+1 by grind) (show a+1 < b+1 by grind)
    (by rw [(k a l).1]; dsimp only; grind)
    (by rw [(k b (by grind)).1]; dsimp only; grind)
  have p := (k (z-1) (by grind)).2
  rw [show z-1+1=z by grind] at p
  dsimp only at p
  exact ⟨z-1,by grind,by grind,by grind⟩

#print axioms D.rolle
end Short
