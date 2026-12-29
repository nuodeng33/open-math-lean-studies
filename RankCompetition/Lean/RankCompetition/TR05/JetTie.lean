module

public import RankCompetition.TR05.JetWeights

/-!
The last partition has a unique double block. Its derivative factors through the real confluence map.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open RankCompetition.TR05.Group RankCompetition.TR05.Confluence

variable {I K Q : Type} [Fintype I] [Fintype K] [Fintype Q] (H : Chart K Q)
  {b : I → ℕ} {i : I}

omit [Fintype K] [Fintype Q] in
theorem unique_large (hb : ∀ j, 0 < b j)
    (he : Fintype.card I + 1 = ∑ j, b j) :
    ∃ i, b i = 2 ∧ ∀ j, j ≠ i → b j = 1 := by
  obtain ⟨k,hk⟩ := has_large (show Fintype.card I < ∑ j, b j by omega)
  let f (j : I) : ℕ := if k = j then 2 else 1
  have hle (j : I) : f j ≤ b j := by
    by_cases h : k = j
    · subst j;simpa [f] using hk
    · simpa [f,h] using (show 1 ≤ b j from hb j)
  have heq : ∑ j, f j = ∑ j, b j := by
    rw [← he]
    have hc (j : I) : f j = 1 + if k = j then 1 else 0 := by simp [f]; split <;> decide
    simp [hc,sum_add_distrib]
  have hsame (j : I) : f j = b j := by
    by_contra hne
    exact (sum_lt_sum (s:=univ) (fun i _ => hle i)
      ⟨j,mem_univ _,lt_of_le_of_ne (hle j) hne⟩).ne heq
  exact ⟨k,(hsame k).symm.trans (ite_eq_left rfl),
    fun j hj => (hsame j).symm.trans (ite_eq_right (Ne.symm hj))⟩

def pairNodes (hb : ∀ j, 0 < b j) (hi : b i = 2) (x : Data b (Option K)) :
    Nodes Unit {j // j ≠ i} K :=
  (fun _ => (restOf (x i ⟨0,hb i⟩),restOf (x i ⟨1,by omega⟩)),
    fun j => restOf (x j ⟨0,hb j⟩))

def pairWeights (hb : ∀ j, 0 < b j) (hi : b i = 2) (x u : Data b (Option K)) :
    Weights Unit {j // j ≠ i} K :=
  (fun _ => dualWeight (x i ⟨0,hb i⟩) (x i ⟨1,by omega⟩)
      (u i ⟨0,hb i⟩) (u i ⟨1,by omega⟩),
    fun j => singleWeight (x j ⟨0,hb j⟩) (u j ⟨0,hb j⟩))

theorem landed (hb : ∀ j, 0 < b j) (hi : b i = 2) (ho : ∀ j, j ≠ i → b j = 1)
    (x u : Data b (Option K)) :
    fderiv ℝ (output (radialMask H) b) x u =
      columns H {()} (pairNodes hb hi x) (pairWeights hb hi x u) := by
  funext q
  have hp : PMap (output (radialMask H) b) := fixed_poly _ _
  apply (line_value hp x u q).unique
  let P (j : I) (s : ℝ) :=
    (item (radialMask H q) (x j+s • u j)).coeff (b j - 1)
  change HasDerivAt (fun s => ∑ j, P j s) _ 0
  simp_rw [Fintype.sum_eq_add_sum_subtype_ne (fun j => P j _) i]
  rw [columns_apply,Fintype.sum_unique,block,ite_eq_left (mem_singleton_self ())]
  simp only [Finset.sum_apply, Pi.add_apply]
  apply HasDerivAt.fun_add
  · exact second_path H hi (x i) (u i) q ⟨0,hb i⟩ ⟨1,by omega⟩ rfl rfl
  · exact HasDerivAt.fun_sum fun (j : {j // j ≠ i}) _ =>
      first_path H (ho j j.property) (x j) (u j) q ⟨0,hb j⟩

theorem contains (hb : ∀ j, 0 < b j) (hi : b i = 2) (ho : ∀ j, j ≠ i → b j = 1)
    (x : Data b (Option K))
    (v : tangentImage (output (radialMask H) b) x) (t : Unit → ℝ) :
    (v.val,t) ∈ (augmented H {()} (pairNodes hb hi x)).range := by
  obtain ⟨u,hu⟩ := v.property
  let w : Weights Unit {j // j ≠ i} K := (fun l => (0,t l,0),0)
  refine ⟨pairWeights hb hi x u + w,?_⟩
  rw [augmented_apply,map_add,← landed H hb hi ho]
  have hz : columns H {()} (pairNodes hb hi x) w = 0 := by
    rw [columns_apply]
    simp [block,w,doublet]
  rw [hz,add_zero]
  refine Prod.ext hu ?_
  funext l
  simp [marks,pairWeights,dualWeight,w]

theorem final_good (hb : ∀ j, 0 < b j) (hi : b i = 2) (ho : ∀ j, j ≠ i → b j = 1)
    (x : Data b (Option K))
    (hm : (Fintype.card I + 1) * Fintype.card (Option K) - 1 ≤
      finrank ℝ (tangentImage (output (radialMask H) b) x)) :
    Confluence.Good H {()} (pairNodes hb hi x) := by
  let U := augmented H {()} (pairNodes hb hi x)
  let M := tangentImage (output (radialMask H) b) x
  let L : M × (Unit → ℝ) →ₗ[ℝ] (Q → ℝ) × (Unit → ℝ) :=
    M.subtype.prodMap LinearMap.id
  have hl : Function.Injective L := by
    rintro ⟨v,t⟩ ⟨u,s⟩ h
    change (v.val,t) = (u.val,s) at h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (show t = s from congrArg Prod.snd h)
  have hr : L.range ≤ U.range := by
    rintro _ ⟨⟨v,t⟩,rfl⟩
    exact contains H hb hi ho x v t
  have h₁ := Submodule.finrank_mono hr
  rw [LinearMap.finrank_range_of_inj hl,finrank_prod,finrank_pi,Fintype.card_unit] at h₁
  have hp : Fintype.card {j // j ≠ i} + 1 = Fintype.card I := by
    rw [← Fintype.card_option]
    exact Fintype.card_congr (Equiv.optionSubtypeNe i)
  have hdim : finrank ℝ (Weights Unit {j // j ≠ i} K) =
      (Fintype.card I + 1) * Fintype.card (Option K) := by
    rw [← hp]
    simp only [Weights,Tang,Pt,Duo,finrank_prod,finrank_pi_fintype,Fintype.card_unit,
      Fintype.card_option,finrank_self,sum_const,card_univ,smul_eq_mul]
    ring
  have hc := U.finrank_range_add_finrank_ker
  rw [hdim] at hc
  change _ ≤ finrank ℝ M at hm
  have hk : U.ker = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  exact LinearMap.ker_eq_bot.mp hk
end RankCompetition.TR05.Jet
