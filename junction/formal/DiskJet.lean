import DiskTaylor
import DiskCont
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace DiskProof
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

variable {f g : Plane R} {a' b' c' d' : R}

def Axes (f : Plane R) (x y a b c d : R) :=
  Taylor (fun h => f (x+h) y) a b ∧ Taylor (fun h => f x (y+h)) c d

theorem Axes.const (u : R) : Axes (fun _ _ => u) x y 0 0 0 0 :=
  ⟨Taylor.const _,Taylor.const _⟩

theorem Axes.add (h : Axes f x y a b c d) (k : Axes g x y a' b' c' d') :
    Axes (fun i j => f i j + g i j) x y (a+a') (b+b') (c+c') (d+d') :=
  ⟨h.1.add k.1,h.2.add k.2⟩

theorem Axes.mul (h : Axes f x y a b c d) (k : Axes g x y a' b' c' d') :
    Axes (fun i j => f i j*g i j) x y
      (a*g x y+f x y*a') (b*g x y+a*a'+f x y*b')
      (c*g x y+f x y*c') (d*g x y+c*c'+f x y*d') := by
  have u := h.1.mul k.1
  have v := h.2.mul k.2
  simp only [Semiring.add_zero] at u v
  exact ⟨u,v⟩

theorem Axes.sq (h : Axes f x y a b c d) :
    Axes (fun i j => (f i j)^2) x y
      (2*f x y*a) (2*f x y*b+a^2) (2*f x y*c) (2*f x y*d+c^2) := by
  have u := h.1.sq
  have v := h.2.sq
  simp only [Semiring.add_zero] at u v
  exact ⟨u,v⟩

theorem Axes.quadratic (e Z x y : R) :
    Axes (fun i j => e*rad Z i j) x y (2*e*(x-Z)) e (2*e*y) e := by
  constructor <;> apply Taylor.exact <;> intro t <;> unfold rad <;> grind

/-- Scalar identity f Δf = |∇f|² obeyed by the squared modulus of
    a holomorphic function, including at its zeros. -/
def LogJet (f : Plane R) (x y : R) :=
  ∃ a b c d, Axes f x y a b c d ∧ 2*f x y*(b+d) = a^2+c^2

theorem LogJet.mul (h : LogJet f x y) (k : LogJet g x y) :
    LogJet (fun i j => f i j*g i j) x y := by
  obtain ⟨a,b,c,d,u,p⟩ := h
  obtain ⟨i,j,l,m,v,q⟩ := k
  refine ⟨_,_,_,_,u.mul v,?_⟩
  have t := congrArg (fun r => r*(g x y)^2) p
  have z := congrArg (fun r => r*(f x y)^2) q
  dsimp only at *
  grind

theorem LogJet.const (k : R) : LogJet (fun _ _ => k) x y :=
  ⟨_,_,_,_,Axes.const k,by grind⟩

/-- The four scalar quadratic expansions along the coordinate axes
    of U+iV are the restrictions of its complex Taylor expansion. -/
def Hol (U V : Plane R) (x y : R) :=
  ∃ a b c d, Axes U x y a b (-c) (-b) ∧ Axes V x y c d a (-d)

def norm (U V : Plane R) : Plane R := fun x y => (U x y)^2 + (V x y)^2

theorem Hol.jet (h : Hol f g x y) : LogJet (norm f g) x y := by
  obtain ⟨a,b,c,d,u,v⟩ := h
  refine ⟨_,_,_,_,u.sq.add v.sq,?_⟩
  unfold norm
  grind

theorem affineHol (a b : R) :
    Hol (fun x _ => a+b*x) (fun _ y => b*y) x y := by
  refine ⟨b,0,0,0,?_,?_⟩ <;> constructor <;> apply Taylor.exact <;> intro h <;> grind

structure Regular (Z r : R) (f : Plane R) : Prop where
  cont : ∀ x y, rad Z x y ≤ r^2 → Cont f x y
  jet : ∀ x y, rad Z x y < r^2 → LogJet f x y

theorem Regular.mul (h : Regular Z r f) (k : Regular Z r g) :
    Regular Z r (fun i j => f i j*g i j) :=
  ⟨fun _ _ p => (h.cont _ _ p).mul (k.cont _ _ p),
    fun _ _ p => (h.jet _ _ p).mul (k.jet _ _ p)⟩

theorem Regular.const (a : R) : Regular Z r (fun _ _ => a) :=
  ⟨fun _ _ _ => Cont.const _,fun _ _ _ => LogJet.const _⟩

theorem Regular.affine (a b : R) :
    Regular Z r (norm (fun x _ => a+b*x) (fun _ y => b*y)) :=
  ⟨fun _ _ _ => ((Cont.const a).add ((Cont.const b).mul Cont.real)).sq.add
     ((Cont.const b).mul Cont.imag).sq,fun _ _ _ => (affineHol a b).jet⟩

#print axioms Regular.mul
#print axioms Hol.jet

end DiskProof
