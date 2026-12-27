import RegTwo
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered
open YLow Moments Upper Short.Vol Short.Green
namespace Short.RI
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable {r s x y z t a b c e d m n L K : R} {f g u v w F G h : R → R}

variable {H : R}

theorem front (hc : CompleteUnit R) (hb : 0 ≤ b) (hl : 0 < c) (unit : b+c=1)
    (hH : 1 < H) (i : Asym.Tie b c H L) :
    ∃ a K y t, 0<a ∧ L=4*a ∧ L<1 ∧ 1<K ∧ K≤H ∧ 0<y ∧ 0<t ∧ y+t<1 ∧
      Two b c L 1 H (layer a L K) (layer y (y+t) H) := by
  obtain ⟨Z,l,j,k,o,z,v,_,y,m,n,g,M,e,u,f,w⟩ := i
  subst L
  have d := layerSegment hc (by grind : 0 < Z.L) (by grind : Z.a ≤ Z.L) (le_of_lt z) v
  have s := layerSegment hc zero_lt_one (by grind : y ≤ y+Z.t) (le_of_lt hH) (le_refl _)
  refine ⟨Z.a,Z.K,y,Z.t,j,k,o,z,v,m,n,g,two hc hb hl unit d s ?_ u f w⟩
  intro r hr
  obtain ⟨q⟩ := solverExists d
  obtain ⟨p⟩ := solverExists s
  obtain ⟨a,b,near,far,dst⟩ := (e r hr _).mpr rfl
  rw [shortLoad hc j k o q hr near,longLoad hc m n g p hr far] at dst
  exact reaches hc hb hl unit q p hr dst

theorem side (hc : CompleteUnit R) (hb : 0 ≤ b) (hl : 0 < c) (unit : b+c=1)
    (hH : 1 < H) (i : Asym.Rev.Tie b c H L) :
    ∃ a K y t, 0<a ∧ L=4*a ∧ L<1 ∧ 1<K ∧ K≤H ∧ 0<y ∧ 0<t ∧ y+t<1 ∧
      Two b c 1 L H (layer y (y+t) H) (layer a L K) := by
  obtain ⟨Z,l,j,k,o,z,v,_,y,m,n,g,M,e,u,f,w⟩ := i
  subst L
  have d := layerSegment hc (by grind : 0 < Z.L) (by grind : Z.a ≤ Z.L) (le_of_lt z) v
  have s := layerSegment hc zero_lt_one (by grind : y ≤ y+Z.t) (le_of_lt hH) (le_refl _)
  refine ⟨Z.a,Z.K,y,Z.t,j,k,o,z,v,m,n,g,two hc hb hl unit s d ?_ u f w⟩
  intro r hr
  obtain ⟨q⟩ := solverExists d
  obtain ⟨p⟩ := solverExists s
  obtain ⟨a,b,near,far,dst⟩ := (e r hr _).mpr rfl
  rw [shortLoad hc j k o q hr near,longLoad hc m n g p hr far] at dst
  exact reaches hc hb hl unit p q hr dst

/-- For every fixed interior junction and every supercritical value
of the scaled length, every sufficiently large contrast allows both
orientations of a shorter reflector. The other reflector has length
one. Each material uses one rectangular high-speed interval. -/
theorem sharp (hc : CompleteUnit R) (hb : 0 < b) (hl : 0 < c) (unit : b+c=1)
    (gap : 4*(b^2+c^2) < 9*s^2) :
    ∃ H₀ : R, ∀ H, H₀ < H → 1 < H ∧ (∃ L, 0 < L ∧ H*L^2=s^2) ∧
      ∀ L, 0 < L → H*L^2=s^2 →
        (∃ a K y t, 0<a ∧ L=4*a ∧ L<1 ∧ 1<K ∧ K≤H ∧ 0<y ∧ 0<t ∧ y+t<1 ∧
          Two b c L 1 H (layer a L K) (layer y (y+t) H)) ∧
        (∃ a K y t, 0<a ∧ L=4*a ∧ L<1 ∧ 1<K ∧ K≤H ∧ 0<y ∧ 0<t ∧ y+t<1 ∧
          Two b c 1 L H (layer y (y+t) H) (layer a L K)) := by
  obtain ⟨H₀,i⟩ := Asym.Rev.sharp hc hb hl unit gap
  refine ⟨H₀,?_⟩
  intro H t
  obtain ⟨u,v,g⟩ := i H t
  refine ⟨u,v,?_⟩
  intro L l z
  obtain ⟨m,n⟩ := g L l z
  exact ⟨front hc (le_of_lt hb) hl unit u m,side hc (le_of_lt hb) hl unit u n⟩

#print axioms sharp

end Short.RI
