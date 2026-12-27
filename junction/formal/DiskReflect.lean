import DiskHol
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
namespace DiskProof
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D : R} {n k p : Nat}

variable {f : R → R} {U V P Q : Plane R}

theorem Taylor.reverse (h : Taylor f a b) : Taylor (fun t => f (-t)) (-a) b := by
  obtain ⟨d,p,g,⟨M,hM,k⟩,e⟩ := h
  let u := fun i t => -(g i (-t))
  have j : Bdd u := by
    refine ⟨M,hM,?_⟩
    intro i t l m q w
    have := k i (-t) l m (by grind) (by grind)
    unfold u; grind
  refine ⟨d,p,u,j,?_⟩
  intro t l m
  dsimp only
  rw [e (-t) (by grind) (by grind),show -(0:R)=0 by grind]
  unfold u; grind

theorem Taylor.neg (h : Taylor f a b) : Taylor (fun t => -f t) (-a) (-b) := by
  obtain ⟨d,p,u,k,e⟩ := h
  refine ⟨d,p,_,k.neg,?_⟩
  intro t l m
  dsimp only
  rw [e t l m]; grind

def mirror (U : Plane R) : Plane R := fun x y => U (-x) (-y)

theorem Near.mirror {f : R → R → Prop} (h : Near (-x) (-y) f) :
    Near x y (fun i j => f (-i) (-j)) := by
  obtain ⟨d,p,h⟩ := h
  refine ⟨d,p,?_⟩
  intro i j l r
  unfold Close at *
  exact h _ _ (by grind) (by grind)

theorem Cont.mirror (h : Cont U (-x) (-y)) : Cont (mirror U) x y :=
  fun _ e => (h _ e).mirror

theorem Axes.mirror (h : Axes U (-x) (-y) a b c d) :
    Axes (mirror U) x y (-a) b (-c) d := by
  have l := h.1.reverse
  have r := h.2.reverse
  have g : (fun t => U (-x + -t) (-y)) = fun t => DiskProof.mirror U (x+t) y := by
    funext t; unfold DiskProof.mirror; rw [show -(x+t) = -x + -t by grind]
  have z : (fun t => U (-x) (-y + -t)) = fun t => DiskProof.mirror U x (y+t) := by
    funext t; unfold DiskProof.mirror; rw [show -(y+t) = -y + -t by grind]
  rw [g] at l; rw [z] at r
  exact ⟨l,r⟩

theorem Hol.mirror (h : Hol U V (-x) (-y)) : Hol (mirror U) (mirror V) x y := by
  obtain ⟨a,b,c,d,u,v⟩ := h
  exact ⟨-a,b,-c,d,u.mirror,v.mirror⟩

theorem Hol.add (h : Hol U V x y) (g : Hol P Q x y) :
    Hol (fun i j => U i j+P i j) (fun i j => V i j+Q i j) x y := by
  obtain ⟨a,b,c,d,u,v⟩ := h
  obtain ⟨w,s,t,z,p,q⟩ := g
  refine ⟨a+w,b+s,c+t,d+z,?_,?_⟩
  · rw [show -(c+t) = -c + -t by grind,show -(b+s) = -b + -s by grind]
    exact u.add p
  rw [show -(d+z) = -d + -z by grind]
  exact v.add q

theorem Hol.neg (h : Hol U V x y) :
    Hol (fun i j => -U i j) (fun i j => -V i j) x y := by
  obtain ⟨a,b,c,d,⟨u,p⟩,⟨v,q⟩⟩ := h
  exact ⟨-a,-b,-c,-d,⟨u.neg,p.neg⟩,⟨v.neg,q.neg⟩⟩

def odd (U : Plane R) : Plane R := fun x y => U x y + -(mirror U x y)
def even (U : Plane R) : Plane R := fun x y => U x y + mirror U x y

theorem mirrorRad (x y : R) : rad 0 (-x) (-y) = rad 0 x y := by unfold rad; grind

#print axioms Hol.mirror

end DiskProof
