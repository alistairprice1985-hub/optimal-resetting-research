import PositionCapCost
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open DiskProof Moments Short.Vol Short.RI Arbor Bridge
namespace Prism.PositionCap
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {a b c d e x y z Z r t s w v A B K D M L X Y W δ ε ρ u α q : R} {n k p i j N m : Nat}
variable {β μ ω τ l : Nat → R} {F H J : Table R}
open Witness (Abs)
open Backdrop (chunk single)
open Horizon Precision BarrierCap JunctionLink
variable {w₀ w₁ w₂ : R → R} {f:R→R}

variable {U V P : R → YLow.Jet R} {T T₁ T₂ : R → High.Block R}
variable {φ φ₁ φ₂ : R → R}
variable [Euclidean R] {G:Plane R}

/-- Count a low-frequency prefix directly with the reciprocal-frequency
part of the shifted-disk bound. -/
theorem lowPay {u:Nat→R} (ha:0<a) (dp:0<D) (ad:1≤D*a)
    (ht:0<t) (lt:t*D≤(p:R)+1)
    (l:Count.Band u n a Z) (j:Count.Scaled τ u n K)
    (bl:Count.Blaschke u n Z a 2000)
    (below:∀i,i<n→K*τ i≤t^2) : (n:R)≤10^15*((p:R)+1)+(p:R)+1000 := by
  obtain ⟨f,b,h⟩:=Count.low l (by grind) bl
  have bound (i)(q:i<n):u i≤t:=Count.ordered (lt_of_lt_of_le ha (l _ q).1) ht (by
    rw [j i q];exact below i q)
  have g:partialSum (fun _=>a) n≤partialSum (fun i=>t*f i) n:=
    Count.sum_mono (fun i q=>le_trans (h i q).2
      (mul_le_mul_of_nonneg_right (bound i q) (h i q).1))
  rw [constSum,Count.sum_scale] at g
  have w:=mul_le_mul_of_nonneg_left (le_trans g (mul_le_mul_of_nonneg_left b (le_of_lt ht))) (le_of_lt dp)
  have v:=mul_le_mul_of_nonneg_right ad (cast_nn (R:=R) n)
  have :=cast_nn (R:=R) p
  grind

theorem weighted (hc:CompleteUnit R) (hk:1≤K)
    (p₀ : Physical w₀ w₁ w₂ b c d e K F T T₁ T₂ φ φ₁ φ₂ U V P)
    (hr:0<r) (eq:2*(φ₁ r+φ₂ r)=3) (hz:0<Z) (ze:Z^2=K*r)
    (v:Focus F n K Z r G)
    (sp:0<s) (sr:s≤r) (dp:0<D) (sc:1≤s*(K*D^2))
    (ht:0<t) (lt:t*D≤(p:R)+1)
    (roots:Roots (Stationary F) n r τ)
    (edge:∀i,i<n → s≤τ i) (level:∀i,i<n → F 0 (τ i)=M)
    (pos:M<F 0 s) (floor:I (I w₀) 1≤M)
    (pay:4*(M-I (I w₀) 1)≤F 0 s-I (I w₀) 1) :
    Few τ n K t (10^15*((p:R)+1)+(p:R)+1000) := by
  have k : 0<K := by grind
  obtain ⟨a,ap,ae⟩ := positiveRoot hc (mul_pos k sp)
  have az : a≤Z := Count.ordered ap hz (by
    rw [ae,ze]; exact mul_le_mul_of_nonneg_left sr (le_of_lt k))
  have ad : 1≤D*a := Count.ordered zero_lt_one (mul_pos dp ap) (by
    rw [show (D*a)^2=a^2*D^2 by grind,ae];grind)
  obtain ⟨p₁,g,i,j,x,y,C⟩ := centerExists p₀ hc k sp ap ae
  let f : Map R := fun z => plane p₁ g i j x y z+real ((P 0).v-M)
  have e0 := (p₀.fixedBasal hc).1
  have pr : ((8*(106*2):Nat):R)≤2000 := by
    change ((1696:Nat):R)≤2000
    rw [show ((1696:Nat):R)=1696 from Semiring.natCast_eq_ofNat 1696]
    grind
  intro m mn below
  obtain ⟨_,q⟩ := C.regular (m+3)
  have roots' := prefixRoots roots mn
  obtain ⟨u,l,J⟩ := place hc k az ap ae ze roots' (fun i h=>edge i (by omega))
  apply lowPay ap dp ad ht lt l J _ below
  apply Bridge.fixedPrice (f:=f) hc k ap az sp ae _ _ pos _ pr l (v.ladder _) roots' J
    (fun i h=>level i (by omega))
  · intro w h
    exact (q w h).primal.add (Germ.const _)
  · intro t ht
    unfold f
    rw [C.axis p₀ hc k ht]
    apply Bridge.ext <;> simp <;> grind
  intro z left right
  have big := (fixedScale z k ap hz ae ze left right rfl).1
  exact levelPrice (C.bound p₀ hc hk hr eq sp sr ap hz ae ze z left right) big
    (by rw [e0]; exact floor) (by rw [e0]; exact pay)

#print axioms weighted
end Prism.PositionCap
