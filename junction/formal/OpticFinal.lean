import OpticSynthesis
import OpticLow
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Bridge
namespace Optical
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [Euclidean R] {a b c d s t x y w r h l L B X Y : R} {n k j i : Nat}
  {p q : Nat → R} {u v z U V W : C R}
open Correct.Barrier Lattice
structure Certificate (p : Nat → R) (n : Nat) (d y t : R) (k : Nat)
    (js : List (Tile R)) : Prop where
  structureOK : Ordered p n d y k js
  clock : ∀ J ∈ js, Calibrated J y
  bounds : Range js (y^k) 1
  size : t^k-1≤8*width js ∧ width js≤t^k-1
  low : ∀ {w f g : R → R} {K L lam r x : R} {v U : C R}, Trace w L K r f g →
    1≤L → (∀ s,0<s → s<L → w s*r=1024*(lam^2-1)) → Delay x y (lam-1) →
    Signal (real lam) (real x) (real 1) v U (real (-g 0)*U) js →
    (approxArm p n d y (real lam) (real x)).re≤v.re
  high : ∀ {A B C' D : R → R} {L : R} {z W v U : C R}, Tail L z A B C' D →
    0<z.re → 1≤mag z → mag W≤1 → 16*mag W^k≤1 →
    Signal z W (real 1) v U ((⟨-C' 0,-D 0⟩ : C R)*U) js →
    mag (v-approxArm p n d y z W)≤96*mag z*mag W^k
theorem Plan.certificate (m : Plan p n d y) (hc : CompleteUnit R) (l : 1≤t)
    (e : t*y=1) (k : Nat) : ∃ js : List (Tile R), Certificate p n d y t k js := by
  obtain ⟨js,o,c,s,u,v⟩ := m.design hc l e k
  refine ⟨js,o,c,s,⟨u,v⟩,?_,?_⟩
  · intro w f g K L z r x a U j i w0 h q
    have dz := h.hp
    have u := tailFloor (l:=z) j zero_lt_one i (by grind) (by intro s m n;rw [w0 s m n];grind)
    exact o.low m hc q h (by grind)
  intro A B C' D L z W a U j zp zn wn small h
  apply o.high m hc h (le_of_lt zp) wn _ small
  apply m.passive zp
  have := j.passive hc zp zn
  unfold dot;dsimp;grind

theorem scattering {γ : R} {m : Nat} (hc : CompleteUnit R) (c : Clock a h n) (g : Size p m n γ)
    (tiny : 17408*γ≤1) (l : 2≤3*d) (u : d≤2) (i : 0<y) (j : y≤1) (b : 1≤t) (e : t*y=1)
    (N k : Nat) : ∃ js : List (Tile R), Certificate (synth a p m) N d y t k js :=
  (ready hc c g tiny l u i j N).certificate hc b e k
#print axioms scattering
end Optical
