import GapUnique

/-! Normalization by a compact closed-graph argument. No choice of nodes is
assumed continuous and no root ordering is required in this step. -/
noncomputable section
open Real Set
namespace BrownianSpan

variable {m : ℕ}

theorem continuousMoment (k : ℕ) : Continuous (fun ν => moment ν k) := by
  unfold moment
  exact (continuous_id.mul ((continuous_cos.comp continuous_arctan).pow _)).mul
    (continuous_sin.comp (continuous_const.mul continuous_arctan))

theorem continuousMass : Continuous (fun z : ArrayData m => (asRule z).mass) := by
  apply continuous_finset_sum
  intro i _
  exact ((continuous_apply i).comp continuous_snd).mul
    (continuous_exp.comp ((continuous_apply i).comp continuous_fst))

private theorem closedMatches :
    IsClosed {p : ℝ × ArrayData m | (asRule p.2).Matches p.1 (2*m)} := by
  let L := fun (k : ℕ) (p : ℝ × ArrayData m) =>
    ∑ i, p.2.2 i * term k (p.2.1 i)
  have C (k : ℕ) : Continuous (L k) := by
    apply continuous_finset_sum
    intro i _
    exact ((continuous_apply i).comp (continuous_snd.comp continuous_snd)).mul
      ((((continuous_apply i).comp (continuous_fst.comp continuous_snd)).pow k).div_const _)
  have e : {p : ℝ × ArrayData m | (asRule p.2).Matches p.1 (2*m)} =
      ⋂ k : ℕ, ⋂ (_ : k < 2*m), {p | L k p = moment p.1 k} := by
    ext p
    simp only [mem_setOf_eq,mem_iInter]
    rfl
  rw [e]
  exact isClosed_iInter (fun k => isClosed_iInter (fun _ =>
    isClosed_eq (C k) ((continuousMoment k).comp continuous_fst)))

def graphOfRules (e : Endpoints m) :=
  {p : ℝ × ArrayData m | p.1 ∈ Icc 0 (tiltBound m) ∧ Admissible e p.1 p.2}

theorem compactRules (e : Endpoints m) : IsCompact (graphOfRules e) := by
  let X := Set.pi univ (fun _ : Fin m => Icc (floorNode e) e.b)
  let W := Set.pi univ (fun _ : Fin m => Icc (0:ℝ) 1)
  have cx : IsCompact X := isCompact_univ_pi (fun _ => isCompact_Icc)
  have cw : IsCompact W := isCompact_univ_pi (fun _ => isCompact_Icc)
  have c : IsCompact (Icc 0 (tiltBound m) ×ˢ (X ×ˢ W)) :=
    isCompact_Icc.prod (cx.prod cw)
  have eq : graphOfRules e = (Icc 0 (tiltBound m) ×ˢ (X ×ˢ W)) ∩
      {p : ℝ × ArrayData m | (asRule p.2).Matches p.1 (2*m)} := by
    ext p
    simp only [graphOfRules, Admissible, X,W,mem_setOf_eq,mem_inter_iff,
      mem_prod,mem_pi,mem_univ,forall_const,mem_Icc]
    tauto
  rw [eq]
  exact c.inter_right closedMatches

theorem normalizedArray (e : Endpoints m) (hm : 2 ≤ m) :
    ∃ ν ∈ Ioo 0 (tiltBound m), ∃ z : ArrayData m, Admissible e ν z ∧
      Function.Injective z.1 ∧ (∀ i, 0 < z.2 i) ∧ (asRule z).mass = 1 := by
  let I := Icc 0 (tiltBound m)
  let f := fun p : ℝ × ArrayData m => (asRule p.2).mass
  let lo := Prod.fst '' (graphOfRules e ∩ {p | f p ≤ 1})
  let hi := Prod.fst '' (graphOfRules e ∩ {p | 1 ≤ f p})
  have cf : Continuous f := continuousMass.comp continuous_snd
  have cl : IsClosed lo :=
    (((compactRules e).inter_right (isClosed_le cf continuous_const)).image
      continuous_fst).isClosed
  have ch : IsClosed hi :=
    (((compactRules e).inter_right (isClosed_le continuous_const cf)).image
      continuous_fst).isClosed
  have cov : I ⊆ lo ∪ hi := by
    intro ν hν
    obtain ⟨z,hz,_,_⟩ := arraysExist e hm hν.1 hν.2
    rcases le_total (asRule z).mass 1 with l|h
    · exact Or.inl ⟨(ν,z),⟨⟨hν,hz⟩,l⟩,rfl⟩
    · exact Or.inr ⟨(ν,z),⟨⟨hν,hz⟩,h⟩,rfl⟩
  have hp := (tiltPositive hm).le
  have left : (I ∩ lo).Nonempty := by
    obtain ⟨z,hz,_,_⟩ := arraysExist e hm (le_refl 0) hp
    have he := zeroMass hm hz
    have h₀ : 0 ∈ I := ⟨le_rfl,hp⟩
    exact ⟨0,h₀,(0,z),⟨⟨h₀,hz⟩,he.le.trans zero_le_one⟩,rfl⟩
  have right : (I ∩ hi).Nonempty := by
    obtain ⟨z,hz,_,_⟩ := arraysExist e hm hp le_rfl
    have he := Rule.massAbove _ hm (fun i _ => (hz.2.2 i).1) hz.1
    have h₁ : tiltBound m ∈ I := ⟨hp,le_rfl⟩
    exact ⟨tiltBound m,h₁,(tiltBound m,z),⟨⟨h₁,hz⟩,he.le⟩,rfl⟩
  obtain ⟨ν,hν,hlo,hhi⟩ := isPreconnected_closed_iff.mp isPreconnected_Icc
    lo hi cl ch cov left right
  obtain ⟨z,hz,inj,w⟩ := arraysExist e hm hν.1 hν.2
  have low : (asRule z).mass ≤ 1 := by
    obtain ⟨⟨v,z'⟩,⟨⟨_,hz'⟩,h⟩,eq⟩ := hlo
    change v=ν at eq
    subst v
    exact (massUnique hm hz.1 hz'.1).le.trans h
  have high : 1 ≤ (asRule z).mass := by
    obtain ⟨⟨v,z'⟩,⟨⟨_,hz'⟩,h⟩,eq⟩ := hhi
    change v=ν at eq
    subst v
    exact le_trans h (massUnique hm hz'.1 hz.1).le
  have pos : 0 < ν := by
    apply lt_of_le_of_ne hν.1
    intro eq
    subst ν
    linarith only [zeroMass hm hz,high]
  have small : ν < tiltBound m := by
    apply lt_of_le_of_ne hν.2
    intro eq
    subst ν
    exact (not_lt.mpr low) (Rule.massAbove _ hm (fun i _ => (hz.2.2 i).1) hz.1)
  exact ⟨ν,⟨pos,small⟩,z,hz,inj,w pos,le_antisymm low high⟩

#print axioms normalizedArray
end BrownianSpan
