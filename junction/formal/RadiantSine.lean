import RadiantBasic

open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Short.Vol Short.RI Short.Taylor Moments Clear ArmAbs
namespace Radiant
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v w K L X Y p q : R} {i j n : Nat}
variable {E f g A B : R → R} {α β : Nat → R}

theorem oddFormula (hc : CompleteUnit R) (s : Density L (fun _ => 1)) (n : Nat)
    (x : R) (hx : Inside L x) :
    Tower.fac (2*n+1) * iter (RI.kernel hc s).op (mono 1) n x=x^(2*n+1) := by
  induction n generalizing x with
  | zero =>
    rw [iter,show 2*0+1=1 by omega,Tower.fac,Tower.fac]
    unfold mono
    simp only [Semiring.natCast_succ,Semiring.natCast_zero]
    grind
  | succ n ih =>
    let k := RI.kernel hc s
    let f := iter k.op (mono 1) n
    have r : Reg L f := admissible (op:=k.op) (k.op.poly 1) n
    have l : ∀ t, Inside L t → Tower.fac (2*n+1+1)*I f t=t^(2*n+1+1) :=
      primitiveMono hc s r (2*n+1) ih
    have u : Reg L (I f) := ofBV (r.map hc)
    rw [show 2*(n+1)+1=2*n+1+1+1 by omega]
    change Tower.fac _ * I (I (wt (fun _ => 1) f)) x=_
    rw [show wt (fun _ => (1:R)) f=f by funext; unfold wt; grind]
    exact primitiveMono hc s u _ l x hx

theorem oddExpansion (hc : CompleteUnit R) (e : Switch.BM.Exponential E) (l : 0≤L) :
    Expansion (ArmAbs.odd L) (fun z => S E z L*z⁻¹) := by
  have s : Density L (fun _ => (1:R)) := ⟨regularC _,fun _ _ => le_refl _⟩
  have eq : coeff (RI.kernel hc s).op (mono 1) L = ArmAbs.odd L := by
    funext n
    unfold coeff ArmAbs.odd
    rw [←oddFormula hc s n L (endpoint l)]
    have := Field.mul_inv_cancel (a:=(Tower.fac (2*n+1):R)) (by have := Tower.pos (R:=R) (2*n+1); grind)
    grind
  obtain ⟨U,V,p⟩ := regPair hc l s
  have h := p.sin.entire (endpoint l)
  have r := p.sin.represent hc p.cos (endpoint l)
  rw [eq] at h r
  refine ⟨h,?_⟩
  intro z hz
  obtain ⟨u,v,_,m,_,q,_,i⟩ := RI.frame l p (sq_nonneg (a:=z))
  have t := (evaluate hc e hz l (Arbor.homogeneousEdge m)).1
  rw [q,i] at t
  have v₀ := congrArg (fun x => x*z⁻¹) t
  have one := Field.mul_inv_cancel (a:=z) (by grind)
  have w : S E z L*z⁻¹=V (z^2) L := by
    rw [show S E z L=z*V (z^2) L by grind,show z*V (z^2) L=V (z^2) L*z by grind,Semiring.mul_assoc,one]
    grind
  rw [w]
  exact r (z^2) sq_nonneg

private theorem ordered (hp : 0≤p) (h : p≤q) (n : Nat) : p^n≤q^n := by
  induction n with
  | zero => simp only [Semiring.pow_zero]; exact le_refl _
  | succ n ih =>
    rw [Semiring.pow_succ,Semiring.pow_succ]
    exact YLow.product (High.pow_nn hp n) hp ih h

theorem evenGap (hc : CompleteUnit R) (e : Switch.BM.Exponential E)
    (l : -q≤p) (u : p≤q) :
    Expansion (ArmAbs.diff q p) (fun z => C E z q-C E z p) := by
  apply subtract hc (expansion hc e q) (expansion hc e p)
  intro i
  unfold coeffs
  apply mul_le_mul_of_nonneg_right _ (le_of_lt (inv_pos_iff.mpr (Tower.pos _)))
  by_cases h : 0≤p
  · exact ordered h u _
  rw [←Reflect.powEven p]
  exact ordered (by grind) (by grind) _

theorem oddPair (hc : CompleteUnit R) (e : Switch.BM.Exponential E)
    (l : -q≤p) (u : p≤q) :
    Expansion (ArmAbs.up q p) (fun z => S E z q*z⁻¹+S E z p*z⁻¹) ∧
    Expansion (ArmAbs.down q p) (fun z => S E z q*z⁻¹-S E z p*z⁻¹) := by
  have aux (t : R) (i : 0≤t) (j : t≤q) :
      Expansion (ArmAbs.up q t) (fun z => S E z q*z⁻¹+S E z t*z⁻¹) ∧
      Expansion (ArmAbs.down q t) (fun z => S E z q*z⁻¹-S E z t*z⁻¹) := by
    have r := oddExpansion hc e i
    have s := oddExpansion hc e (show 0≤q by grind)
    refine ⟨s.add hc r,subtract hc s r (fun n => ?_)⟩
    exact mul_le_mul_of_nonneg_right (ordered i j _) (le_of_lt (inv_pos_iff.mpr (Tower.pos _)))
  by_cases j : 0≤p
  · exact aux p j u
  obtain ⟨r,s⟩ := aux (-p) (by grind) (by grind)
  have h (n : Nat) : ArmAbs.odd (-p) n= -ArmAbs.odd p n := by
    unfold ArmAbs.odd
    rw [Semiring.pow_succ,Semiring.pow_succ,Reflect.powEven]
    grind
  have a (z : R) : S E z (-p)= -S E z p := by
    unfold S; rw [show z*(-p)= -(z*p) by grind,show - -(z*p)=z*p by grind]; grind
  rw [show ArmAbs.up q (-p)=ArmAbs.down q p by funext n;unfold ArmAbs.up ArmAbs.down;rw [h];grind,
    show (fun z => S E z q*z⁻¹+S E z (-p)*z⁻¹)=(fun z => S E z q*z⁻¹-S E z p*z⁻¹) by
      funext z;rw [a];grind] at r
  rw [show ArmAbs.down q (-p)=ArmAbs.up q p by funext n;unfold ArmAbs.up ArmAbs.down;rw [h];grind,
    show (fun z => S E z q*z⁻¹-S E z (-p)*z⁻¹)=(fun z => S E z q*z⁻¹+S E z p*z⁻¹) by
      funext z;rw [a];grind] at s
  exact ⟨s,r⟩

end Radiant

