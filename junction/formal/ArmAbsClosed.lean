import ArmAbsSeries
open Std Lean.Grind Lean.Grind.OrderedRing Lean.Grind.Field.IsOrdered Upper
open Short Short.Taylor Moments
namespace ArmAbs
attribute [local instance] Semiring.natCast
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable {r s t x y z a b c d e h u v w A B C H K L M N P Q S T V W X Y Z δ α β γ ε ρ σ p q : R}
variable {E f g : R → R} {j k i n : Nat} {F G U V₀ : Nat → R} {m : Nat → R → R}
variable {X₀ Y₀ M₀ : Nat → R → R} {f₁ g₁ : R → R}

def Chain (F:Nat → R → R) := ∀ i,D (F i) (F (i+1))
theorem extendNonneg (d:D f g) (v:∀ x,0<x → 0≤f x) (h:0≤x) : 0≤f x := by
  by_cases z:0<x
  · exact v _ z
  rw [show x=0 by grind]
  obtain ⟨s,p,w,b,e⟩ := d.jet 0 (le_refl _)
  have u := (Bdd.const (g 0)).add (Bdd.rate.mul b)
  apply Classical.byContradiction;intro a
  obtain ⟨t,j,k⟩ := keepsign (show 0< -f 0 by grind) (t:=(0:R)) (le_refl _) zero_le_one u.neg
  obtain ⟨y,l,r,q⟩ := smaller p j
  have := v (0+y) (by grind)
  have := e y (by grind) r (by grind)
  have := k y (by grind) q
  grind

theorem extendEq (d:D f g) (u:D f₁ g₁) (v:∀ x,0<x → f x=f₁ x) (h:0≤x) : f x=f₁ x := by
  have := extendNonneg (d.sub u) (by intro x j;rw [v x j];grind) h
  have := extendNonneg (u.sub d) (by intro x j;rw [v x j];grind) h
  grind

theorem Chain.eq (d:Chain X₀) (u:Chain Y₀) (v:∀ x,0<x → X₀ 0 x=Y₀ 0 x)
    (i:Nat) (h:0≤x) : X₀ i x=Y₀ i x := by
  apply extendEq (d i) (u i) _ h
  induction i with
  | zero => exact v
  | succ i ih => exact fun _ j=>(Prism.der (d i)).unique (Prism.der (u i)) ih j

def Leib (U V:Nat → R → R) : Nat → Nat → Nat → R → R
  | 0,i,j,x=>U i x*V j x
  | n+1,i,j,x=>Leib U V n (i+1) j x+Leib U V n i (j+1) x

theorem Leib.chain (u:Chain X₀) (v:Chain Y₀) (n i j:Nat) :
    D (Leib X₀ Y₀ n i j) (Leib X₀ Y₀ (n+1) i j) := by
  induction n generalizing i j with
  | zero => exact (u i).mul (v j)
  | succ n ih => exact (ih (i+1) j).add (ih i (j+1))

theorem Leib.value (V : Nat → R → R) (j:Nat)
    (v:∀ k,1≤k → k≤n → X₀ (i+k) x=0) :
    Leib X₀ V n i j x=X₀ i x*V (j+n) x := by
  induction n generalizing i j with
  | zero => rfl
  | succ n ih =>
    have a : ∀ k,1≤k → k≤n → X₀ (i+1+k) x=0 := by
      intro k u h
      rw [show i+1+k=i+(k+1) by omega];exact v _ (by omega) (by omega)
    rw [Leib,ih j a,ih (j+1) (fun k u h=>v k u (by omega)),v 1 (by omega) (by omega),
      show j+1+n=j+(n+1) by omega]
    grind

theorem Chain.prod (u:Chain X₀) (v:Chain Y₀) (w:Chain M₀)
    (a:∀ x,0<x → X₀ 0 x=M₀ 0 x*Y₀ 0 x)
    (h:0≤x) (l:∀ i,1≤i → i≤n → M₀ i x=0) :
    X₀ n x=M₀ 0 x*Y₀ n x := by
  have z : Chain (fun i => Leib M₀ Y₀ i 0 0) := fun i=>Leib.chain w v i 0 0
  have q := u.eq z a n h
  change X₀ n x=Leib M₀ Y₀ n 0 0 x at q
  rw [q,Leib.value Y₀ 0 (fun k a b=>by rw [Nat.zero_add];exact l k a b),Nat.zero_add]
end ArmAbs
