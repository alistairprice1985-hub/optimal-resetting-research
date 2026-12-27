import OpticTile
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Bridge
namespace Optical
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y : R} {n k j i : Nat}
  {p q : Nat → R} {u v z U V W : C R}
theorem opticalOne (k : Nat) : (1:R)^k=1 := by
  induction k with
  | zero => rw [Semiring.pow_zero]
  | succ k ih => rw [Semiring.pow_succ,ih,Semiring.mul_one]
variable {f : Stage R}
theorem Stage.Good.build (p : f.Good n) (hc : CompleteUnit R) (i : 0<y) (j : y≤1)
    (m : Forward a (f.budget n)) (h : 1≤t) (e : t*y=1) (xp : 0<x)
    (s : Anchor (x*a) (f.rate n y) l b) (k : Nat) :
    ∃ (js : List (Tile R)) (L B : R), js.length=k ∧ (∀ J ∈ js, Calibrated J y) ∧ Layout f l b L B js ∧
      Range js (x*y^k) x ∧ x*width js=f.span n y t k a ∧
      L*(1+(f.exit k).rate n y)=1-(f.exit k).rate n y ∧
      B*(x*f.finish n y k a)=1 := by
  induction k generalizing f l b a x with
  | zero =>
    refine ⟨[],l,b,rfl,?_,⟨rfl,rfl⟩,?_,?_,s.slope,?_⟩
    · intro z hz;cases hz
    · intro z hz;cases hz
    · rw [width,span,Semiring.mul_zero]
    rw [finish];have := s.scale;grind
  | succ k ih =>
    obtain ⟨J,cal,u,v,w,r,g,d⟩ := p.sectionTile hc i j m h e xp s
    obtain ⟨js,L,B,len,allCal,F,H,D,M,N⟩ := ih p.step (p.push (le_of_lt i) j m) (mul_pos xp i) r
    refine ⟨J::js,L,B,by rw [List.length_cons,len],?_,?_,?_,?_,M,?_⟩
    · intro T mem
      rcases List.mem_cons.mp mem with rfl|l
      · exact cal
      exact allCal T l
    · rw [Layout];exact ⟨u,v,w,F⟩
    · have xy : x*y≤x := by have := mul_le_mul_of_nonneg_left j (le_of_lt xp);grind
      intro T mem z g1 g2
      rw [Semiring.pow_succ,show x*(y^k*y)=x*y*y^k by grind]
      rcases List.mem_cons.mp mem with rfl|l
      · obtain ⟨h1,h2⟩ := d z g1 g2
        have yk : y^k≤1 := by
          have u := powWeak (le_of_lt i) j k
          have one : (1:R)^k=1 := opticalOne k
          rw [one] at u;exact u
        have := mul_le_mul_of_nonneg_left yk (le_of_lt (mul_pos xp i))
        grind
      have := H T l z g1 g2;grind
    · rw [width,span,←D,show x*(J.len+width js)=x*J.len+x*width js by grind,g,
        show t*(x*y*width js)=t*y*(x*width js) by grind,e,Semiring.one_mul]
    rw [finish];grind
#print axioms Stage.Good.build
end Optical
