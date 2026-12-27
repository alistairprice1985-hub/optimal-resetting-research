import VolExist
import CrTransfer
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Coexist Cr
namespace Band
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {T : Type} {l : Law T R (fun _ => True)} {X : T → R}
open Short.Vol Short.Taylor
variable {x a r : R} {f : R → R} {j n i : Nat}

theorem speed (R : Type) [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] :
    Speed 1 (fun _ : R => 1) := ⟨⟨_,Short.D.const _⟩,fun _ _ => le_refl _⟩

noncomputable def unitK (hc : CompleteUnit R) : Kernel (1:R) := kernel hc (speed R)

theorem primitiveFact (hc : CompleteUnit R) (m : Regular f)
    (v : ∀ x, Short.Vol.Inside 1 x → a*f x=mono j x) :
    ∀ x, Short.Vol.Inside 1 x → (((j+1:Nat):R)*a)*I f x=mono (j+1) x := by
  intro x hx
  have p : I (mono j) x=I (fun _ => 0) x+a*I f x :=
    (integration hc 1).linear (f:=mono j) (g:=fun _ => 0) (h:=f) (t:=a) (regularMono j)
      (show Regular (fun _ : R => (0:R)) from ⟨_,Short.D.const _⟩) m
      (by intro t ht; rw [v t ht]; grind) x hx
  have z : I (fun _ : R => (0:R)) x=0 := by
    obtain ⟨i,d⟩ := ftc hc (show Regular (fun _ : R => (0:R)) from ⟨_,Short.D.const _⟩)
    exact sameD hc d (Short.D.const _) i (fun _ _ => rfl) x hx
  rw [z] at p
  rw [←integralPower hc j x hx,p]
  grind

def Fact (hc : CompleteUnit R) (i n j : Nat) (a : R) :=
  ∀ x, Short.Vol.Inside 1 x → a*iter (unitK hc).op (mono i) n x=mono j x

theorem start (hc : CompleteUnit R) (i : Nat) : Fact hc i 0 i 1 := by
  intro x _
  rw [iter]
  grind

theorem step (hc : CompleteUnit R) (h : Fact hc i n j a) :
    Fact hc i (n+1) (j+2) (((j+2:Nat):R)*(((j+1:Nat):R)*a)) := by
  let k := unitK hc
  let g := wt (fun _ => (1:R)) (iter k.op (mono i) n)
  have u : Regular g := k.closed (admissible (k.op.poly i) n)
  have jh : ∀ x, Short.Vol.Inside 1 x → a*g x=mono j x := by
    intro x hx
    unfold g wt k
    rw [Semiring.one_mul,h x hx]
  exact primitiveFact hc ⟨_,(ftc hc u).2⟩ (primitiveFact hc u jh)

theorem eval (hc : CompleteUnit R) (h : Fact hc i n j a) :
    a*coeff (unitK hc).op (mono i) 1 n=1 := by
  have := h 1 (endpoint zero_le_one)
  unfold mono at this
  rw [Semiring.one_pow] at this
  exact this

theorem ratio {a x : R} (ha : 0 < a) (p : a*x=1) : x=1/a := by
  rw [Field.div_eq_mul_inv,Semiring.one_mul]
  have := Field.inv_mul_cancel (a:=a) (by grind)
  have := congrArg (fun u => u*x) this
  have := congrArg (fun u => a⁻¹*u) p
  grind

theorem firstC (hc : CompleteUnit R) :
    let u := coeff (unitK hc).op (mono 0) 1
    u 0=1 ∧ u 1=1/2 ∧ u 2=1/24 ∧ u 3=1/720 := by
  have a := step hc (start hc 0)
  have b := step hc a
  have c := step hc b
  have u := eval hc a
  have v := eval hc b
  have w := eval hc c
  simp only [Semiring.natCast_succ,Semiring.natCast_zero] at u v w
  exact ⟨cosInit _ _,ratio (by grind) (by grind),ratio (by grind) (by grind),
    ratio (by grind) (by grind)⟩

theorem firstS (hc : CompleteUnit R) :
    let u := coeff (unitK hc).op (mono 1) 1
    u 0=1 ∧ u 1=1/6 ∧ u 2=1/120 := by
  have a := step hc (start hc 1)
  have b := step hc a
  have u := eval hc a
  have v := eval hc b
  simp only [Semiring.natCast_succ,Semiring.natCast_zero] at u v
  exact ⟨sinInit _ _,ratio (by grind) (by grind),ratio (by grind) (by grind)⟩

#print axioms firstC
#print axioms firstS
end Band
