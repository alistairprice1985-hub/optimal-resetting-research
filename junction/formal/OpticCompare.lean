import OpticFinal
import OpticPhase
import LatticeApprox
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Bridge
namespace Optical
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y : R} {n k j i : Nat}
  {p q : Nat → R} {u v z U V W : C R}
open Lattice Short.RI Short.Vol
variable {E : R → R} {κ γ ε D : R} {m N : Nat} {js : List (Tile R)}
theorem adjusted (hc : CompleteUnit R) (c : Ready E a h d κ L γ ε m n N)
    (g : Size p m n γ) (i : κ≤z.re) (j : mag z≤L)
    (f : u*(real 1+real d*z)=real d*z-real 1)
    (g0 : V*(real 1+real d)=real d-real 1) (e0 : valP p m V=real 0)
    {J : Tile R} (cal : Calibrated J (E (-2*(h*d)))) (len : 0≤J.len)
    (phase : Phase J z W) (w : mag W=E (-2*(h*d)*z.re)) (pd : 0≤D) :
    mag (approxArm (synth a p m) N D (E (-2*(h*d))) z W-
      real D*(z*(real 1+valP p m u)-real 1))≤D*ε := by
  obtain ⟨T,r,rfl,v⟩ := phase
  have y := (c.test hc g i j f len r (Pr.primitive cal.1 hc)
    (fun t l m => le_of_lt (cal.2.1 t ⟨le_of_lt l,le_of_lt m⟩))
    (cal.1.zero hc len) (cal.clock c.exp rfl) v w).2 V g0 e0
  rw [approxArm,show ∀ x b:C R, real D*x-real D*b=real D*(x-b) from
    fun _ _ => by apply Bridge.ext <;> simp <;> grind,magMul,magReal pd]
  exact mul_le_mul_of_nonneg_left y pd
theorem Certificate.complex (hc : CompleteUnit R) (c : Ready E a h d κ L γ ε m n N)
    (g : Size p m n γ) (i : κ≤z.re) (j : mag z≤L)
    (f : u*(real 1+real d*z)=real d*z-real 1)
    (g0 : V*(real 1+real d)=real d-real 1) (e0 : valP p m V=real 0)
    (w : mag W=E (-2*(h*d)*z.re)) (pd : 0≤D)
    (p0 : Certificate (synth a p m) N D (E (-2*(h*d))) t k js) (pk : 0<k)
    {A B' C' D' : R → R} {s : R} (q : Tail s z A B' C' D') (l : 1≤mag z)
    (small : 16*mag W^k≤1)
    (eq : Signal z W (real 1) v U ((⟨-C' 0,-D' 0⟩ : C R)*U) js) :
    mag (v-real D*(z*(real 1+valP p m u)-real 1))≤96*mag z*mag W^k+D*ε := by
  have e := p0.high q (lt_of_lt_of_le c.kp i) l
    (by rw [w];exact le_trans (c.lower i) (le_of_lt c.unit)) small eq
  have y : ∃ J ∈ js, 0≤J.len ∧ Phase J z W := by
    cases js with
    | nil => have t := p0.structureOK.1;rw [List.length_nil] at t;omega
    | cons J js =>
      rw [Signal] at eq
      obtain ⟨_,_,T,_,_,p,a,b,_⟩ := eq
      have r := p0.structureOK.2
      rw [Layout] at r
      exact ⟨J,List.mem_cons.mpr (Or.inl rfl),r.1.len,T,p,a,b⟩
  obtain ⟨J,y,l',t'⟩ := y
  have r := adjusted hc c g i j f g0 e0 (p0.clock J y) l' t' w pd
  let b := approxArm (synth a p m) N D (E (-2*(h*d))) z W
  rw [show ∀ x:C R, v-x=v-b+(b-x) from fun _ => by apply Bridge.ext <;> simp <;> grind]
  apply le_trans (magAdd _ _)
  unfold b;grind
#print axioms Certificate.complex
end Optical
