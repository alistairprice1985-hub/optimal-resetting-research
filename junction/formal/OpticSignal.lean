import OpticLink
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Bridge
namespace Optical
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y : R} {n k j i : Nat}
  {p q : Nat → R} {u v z U V W : C R}
open Short.RI Short.Vol Correct.Barrier
variable {J : Tile R} {E w f g F G u' : R → R} {js : List (Tile R)} {K : R}
theorem Fitted.length (h : Fitted B L js w) : 0≤width js := by
  induction js generalizing w with
  | nil => rw [width];exact le_refl _
  | cons J js ih =>
    rw [Fitted] at h
    have := ih h.2.2
    rw [width];grind
theorem edgeShift (p : Edge w L r 0 f g) (i : 0≤a) (j : a+b≤L) :
    Edge (fun t => w (a+t)) b r 0 (fun t => f (a+t)) (fun t => g (a+t)) := by
  obtain ⟨_,d,e⟩ := p.second
  exact ⟨p.complete,p.first.shift p.complete i j,_,d.shift p.complete i j,
    fun t ht => e _ ⟨by have := ht.1;grind,by have := ht.2;grind⟩⟩
theorem Fitted.realSignal (h : Fitted B L js w)
    (c : ∀ J ∈ js, Calibrated J y) (p : Edge w (width js+L) r 0 f g)
    (u : g (width js+L)=0) (q : Trace u' L K r F G)
    (j : ∀ x,0<x → x<L → u' x=B*1024)
    (e : Switch.BM.Exponential E) (eq : y=E (-2*s)) (i : 0≤l) (k : r*B=l^2-1) :
    ∃ U, Signal (real l) (real (E (-2*s*l))) (real (f 0)) (real (-g 0)) U (real (-G 0)*U) js := by
  induction js generalizing w f g with
  | nil =>
    rw [Fitted] at h
    rw [width,show (0:R)+L=L by grind] at p u
    have m := tailMatch p q u (by intro x a b;rw [h x a b,j x a b])
    refine ⟨real (f 0),rfl,?_⟩
    rw [m]
    apply Bridge.ext <;> simp <;> grind
  | cons J js ih =>
    rw [Fitted] at h
    rw [width,Semiring.add_assoc] at p u
    have t := edgeShift (b:=width js+L) p h.1 (le_refl _)
    obtain ⟨U,z⟩ := ih h.2.2 (fun j hj => c j (List.mem_cons.mpr (Or.inr hj))) t u
    rw [Semiring.add_zero] at z
    obtain ⟨T,v,a,b⟩ := (c J (List.mem_cons.mpr (Or.inl rfl))).phase p.complete e h.1 eq i
    have g0 : J.len≤J.len+(width js+L) := by
      have := h.2.2.length
      have := q.d.len
      grind
    obtain ⟨x1,x2⟩ := oneTile (J:=J) p g0 h.2.1 k
    refine ⟨U,?_⟩
    rw [Signal]
    exact ⟨fun t => real (f t),fun t => real (-g t),T,x1,x2,v,a,b,rfl,rfl,z⟩
#print axioms Fitted.realSignal
end Optical
