import OpticJoinFinal
import BernMain
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Bridge
namespace Optical
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y K : R} {n k j i m : Nat}
  {p q : Nat → R} {u v z U V W : C R}
open Short.RI Short.Vol Brouwer

/- Strengthen the witnesses of OpticTile, OpticBuild and OpticInstall by fixing
   every tile, including the exact reciprocal quadratic on its whole cell. -/
def design (a q t : R) : Tile R :=
  let l := (1-q)*(1+q)⁻¹
  let b := (a*(1+q)^2)⁻¹
  let h := curve a q
  ⟨dist a q t,fun z => (reciprocal l b h z)⁻¹, slope l h, reciprocal l b h⟩

def rows (f : Stage R) (n : Nat) (y t x a : R) : Nat → List (Tile R)
  | 0 => []
  | k+1 => design (x*f.advance n y a) (y*f.next.rate n y) t ::
      rows f.next n y t (x*y) (f.advance n y a) k

theorem Stage.Good.explicitTile {f : Stage R} (p : f.Good n) (hc : CompleteUnit R) (i : 0<y) (j : y≤1)
    (m : Forward a (f.budget n)) (h : 1≤t) (e : t*y=1) (xp : 0<x)
    (s : Anchor (x*a) (f.rate n y) l b) :
    ∃ J : Tile R, J=design (x*f.advance n y a) (y*f.next.rate n y) t ∧ Calibrated J y ∧ Profile J.len J.σ J.b J.ρ ∧
      (1+f.coeff)*l=(1-f.coeff)*J.b 0 ∧ (1+f.coeff)*b=(1-f.coeff)*J.ρ 0 ∧
      Anchor (x*y*(f.advance n y a)) (f.next.rate n y) (J.b J.len) (J.ρ J.len) ∧
      x*J.len=dist (f.advance n y a) (y*f.next.rate n y) t ∧
      ∀ r : R,0≤r → r≤J.len → x*y≤2*J.σ r ∧ J.σ r≤4*x := by
  have nn := le_of_lt i
  have v := p.push nn j m
  let A := f.advance n y a
  let q := y*f.next.rate n y
  have cap := p.step.mixCap nn j nn j
  have endq : t*q=f.next.rate n y := by unfold q;rw [←Semiring.mul_assoc,e,Semiring.one_mul]
  have cap' : -1≤512*(t*q) ∧ 512*(t*q)≤1 := by rw [endq];exact p.step.rateCap nn j
  let L := (1-q)*(1+q)⁻¹
  let B := (x*A*(1+q)^2)⁻¹
  have u : Anchor (x*A) q L B := Anchor.make (mul_pos xp v.pos) cap
  have r : Anchor (x*a*transmit f.coeff q) q L B := by rw [Semiring.mul_assoc];exact u
  have jump := s.jump r (p.anchorLaw nn j) p.tiny
  let c := curve (x*A) q
  let J : Tile R := ⟨dist (x*A) q t,fun z => (reciprocal L B c z)⁻¹,
    slope L c,reciprocal L B c⟩
  have w : t⁻¹=y := by apply cancelRight (show 0<t by grind);rw [Field.inv_mul_cancel (by grind)];grind
  refine ⟨J,rfl,?_,u.profile hc cap' h,?_,?_,?_,distScale xp A q t,?_⟩
  · obtain ⟨E,g⟩ := Switch.BM.existsExp hc
    have b0 := u.timed hc cap' h g
    exact ⟨b0.1,b0.2.1,fun _ de => Eq.trans (u.timed hc cap' h de).2.2 w⟩
  · change (1+f.coeff)*l=(1-f.coeff)*slope L c 0
    unfold slope;grind
  · change (1+f.coeff)*b=(1-f.coeff)*reciprocal L B c 0
    unfold reciprocal;grind
  · have m := u.endState cap' h
    rw [endq,w,show x*A*y=x*y*A by grind] at m
    exact m
  intro z g d
  have n := arcBounds u xp v cap' h g d
  rw [w] at n
  exact n

variable {f : Stage R}
theorem Stage.Good.explicitBuild (p : f.Good n) (hc : CompleteUnit R) (i : 0<y) (j : y≤1)
    (m : Forward a (f.budget n)) (h : 1≤t) (e : t*y=1) (xp : 0<x)
    (s : Anchor (x*a) (f.rate n y) l b) (k : Nat) :
    ∃ (js : List (Tile R)) (L B : R), js=rows f n y t x a k ∧ js.length=k ∧ (∀ J ∈ js, Calibrated J y) ∧ Layout f l b L B js ∧
      Range js (x*y^k) x ∧ x*width js=f.span n y t k a ∧
      L*(1+(f.exit k).rate n y)=1-(f.exit k).rate n y ∧
      B*(x*f.finish n y k a)=1 := by
  induction k generalizing f l b a x with
  | zero =>
    refine ⟨[],l,b,rfl,rfl,?_,⟨rfl,rfl⟩,?_,?_,s.slope,?_⟩
    · intro z hz;cases hz
    · intro z hz;cases hz
    · rw [width,span,Semiring.mul_zero]
    rw [finish];have := s.scale;grind
  | succ k ih =>
    obtain ⟨J,eJ,cal,u,v,w,r,g,d⟩ := p.explicitTile hc i j m h e xp s
    obtain ⟨js,L,B,eqjs,len,allCal,F,H,D,M,N⟩ := ih p.step (p.push (le_of_lt i) j m) (mul_pos xp i) r
    refine ⟨J::js,L,B,by rw [rows,eqjs,eJ],by rw [List.length_cons,len],?_,?_,?_,?_,M,?_⟩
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

theorem Plan.explicitInstall (m : Plan p n d y) (hc : CompleteUnit R)
    (l : 1≤t) (e : t*y=1) (k : Nat) (fit : t^k≤X) (g : 1≤B)
    (lo : 4≤B*(y^k)^2) (hi : 1024*B≤K) :
    Installed p n d y t k B X K (rows (grid p n) n y t 1 (first p n d y) k) := by
  obtain ⟨js,L,U,eqjs,len,c,H,r,w,i,j⟩ := m.good.explicitBuild hc m.yp m.yc m.start l e zero_lt_one m.startAnchor k
  rw [←eqjs]
  rw [Semiring.one_mul] at r w j
  have a := m.length l e k
  have u := m.good.advanced k
  have v := u.rateCap (le_of_lt m.yp) m.yc
  have b : L=reference ((grid p n).exit k) n y := by
    apply cancelRight (show 0<1+((grid p n).exit k).rate n y by grind)
    rw [i,u.referenceEq (le_of_lt m.yp) m.yc]
  have h : U=(density p n d y k)⁻¹ := by
    apply cancelRight (m.endCap k).1
    rw [Field.inv_mul_cancel (by have := (m.endCap k).1;grind)]
    exact j
  rw [b,h] at H
  have o : Ordered p n d y k js := ⟨len,H⟩
  have s1 : t^k-1≤8*width js := by rw [w];exact a.1
  have s2 : width js≤t^k-1 := by rw [w];exact a.2
  have space : 1≤X-width js := by grind
  have yp : 0≤y^k := by
    have ih (j : Nat) : 0≤y^j := by
      induction j with
      | zero => rw [Semiring.pow_zero];exact zero_le_one
      | succ j ih => rw [Semiring.pow_succ];exact mul_nonneg ih (le_of_lt m.yp)
    exact ih k
  obtain ⟨wp,bp⟩ := speedProfile o.2.length c r yp g lo hi (X-width js)
  rw [show width js+(X-width js)=X by grind] at wp
  have xp : 0<X := by have := bp.length;grind
  refine ⟨m,?_,w,space,bp,⟨hc,xp,⟨wp.reg,fun x j => (wp.bound x j).1⟩,fun x j => (wp.bound x j).2⟩,
    ⟨hc,by grind,⟨regularC _,fun _ _ => by grind⟩,fun _ _ => by grind⟩⟩
  refine ⟨o,c,r,⟨s1,s2⟩,?_,?_⟩
  · intro w f g K L z r x a U j i w0 h q
    have dz := h.hp
    have u := tailFloor (l:=z) j zero_lt_one i (by grind) (by intro s m n;rw [w0 s m n];grind)
    exact o.low m hc q h (by grind)
  intro A B C' D L z W a U j zp zn wn small h
  apply o.high m hc h (le_of_lt zp) wn _ small
  apply m.passive zp
  have := j.passive hc zp zn
  unfold dot;dsimp;grind

#print axioms Plan.explicitInstall
end Optical
