module

public import O5WidthOneBound
public import O5SL2Irreducible
public import O5QuadraticRealization
public import MAISSelectionCutoff

@[expose] public section

/-! The exact finite-cutoff law on SL₂(F₅₁₂) for both original
activations, with the actual complete nontrivial character catalog. -/
open Set Finset MeasureTheory MAIS.Decay MAIS.SelectionSupport MAIS.SelectionNonzeroLimit
  MAIS.SelectionRadial MAIS.SelectionLaw
open scoped MatrixGroups
namespace MAIS.O5Regular
noncomputable section
variable {G I : Type} [Group G] [Fintype G] [DecidableEq G] [Fintype I]

theorem at_most_two_in_class (k : Key G) :
    (Finset.univ.filter (fun i => labelOf G i = k)).card ≤ 2 := by
  classical
  let P := Finset.univ.filter (fun i => labelOf G i = k)
  have h : P.image Subtype.val ⊆ k.val := by
    intro χ hχ
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hχ
    have he : labelOf G i = k := (Finset.mem_filter.mp hi).2
    rw [← congrArg Subtype.val he]
    change i.val ∈ paired G i.val
    simp [paired]
  have hk : k.val.card ≤ 2 := by
    obtain ⟨χ,_,hk⟩ := Finset.mem_image.mp k.2
    rw [← hk,paired]
    exact Finset.card_le_two
  have hP : (P.image Subtype.val).card = P.card :=
    Finset.card_image_of_injective _ Subtype.val_injective
  exact hP ▸ (Finset.card_le_card h).trans hk

omit [Group G] [DecidableEq G] in
private theorem center_scale (r : ℝ) (w : G → ℝ) (c : G) :
    MAIS.Decay.center (fun z => r*w z) c = r * MAIS.Decay.center w c := by
  simp only [MAIS.Decay.center,mean,← Finset.mul_sum,mul_div_assoc,mul_sub]

def physicalCentered (quadratic : Bool) (p : Params I G) : LogitTable G :=
  if quadratic then quadraticCentered p else centeredLogits p

theorem one_neuron_rankOne [Unique I] (quadratic : Bool) (p : Params I G) :
    ∃ (u : G → G → ℝ) (w : G → ℝ), physicalCentered quadratic p = rankOneTable u w := by
  let i₀ : I := default
  let f (a b : G) := p.1 i₀ a + p.2.1 i₀ b
  let u (a b : G) := if quadratic then (f a b)^2 else max 0 (f a b)
  refine ⟨u,MAIS.Decay.center (p.2.2 i₀),?_⟩
  have hR (a b : G) : rawLogits p a b = fun c => max 0 (f a b) * p.2.2 i₀ c := by
    funext c
    unfold rawLogits networkLogits
    calc
      _ = p.2.2 i₀ c * max 0 (f a b) := Finset.sum_eq_single i₀
        (fun i _ hi => (hi (Subsingleton.elim i i₀)).elim)
        (fun hi => (hi (Finset.mem_univ _)).elim)
      _ = _ := mul_comm _ _
  have hQ (a b : G) : quadraticLogits p a b = fun c => (f a b)^2 * p.2.2 i₀ c := by
    funext c
    unfold quadraticLogits
    exact Finset.sum_eq_single i₀
      (fun i _ hi => (hi (Subsingleton.elim i i₀)).elim)
      (fun hi => (hi (Finset.mem_univ _)).elim)
  funext a b c
  cases quadratic <;> simp [physicalCentered,quadraticCentered,centeredLogits,hR,hQ,rankOneTable,u,center_scale]

theorem actual_cutoff_empty [Unique I] (hDeg : ∀ i : Species G, 511 ≤ dim G i.val)
    (quadratic : Bool) (p : Params I G) :
    {k : Key G | (1/200 : ℝ) ≤ spectralWeight (labelOf G)
      (Subtype.val : Species G → G → ℂ) (physicalCentered quadratic p) k} = ∅ := by
  obtain ⟨u,w,h⟩ := one_neuron_rankOne quadratic p
  rw [h]
  apply MAIS.SelectionCutoff.empty_keySet_of_pairing_bound (labelOf G)
    (fun i => characterPairing (rankOneTable u w) i.val) (fun i => dim G i.val)
    (logitNorm (rankOneTable u w)) (Real.sqrt_nonneg _) hDeg at_most_two_in_class
  intro i
  obtain ⟨V,hV,hC⟩ := ((chars_iff G i.val).mp i.2).1
  letI := hV
  rw [dim_correct G i.2 V hV hC, ← hC]
  exact rankOne_true_bound V u w

theorem SL2_F512_finite_cutoff_law {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] [Unique I] [Fintype (SL(2,MAIS.O5SL2.F512))]
    [DecidableEq (SL(2,MAIS.O5SL2.F512))] (quadratic : Bool)
    (p : Ω → Params I (SL(2,MAIS.O5SL2.F512))) :
    law μ (1/200 : ℝ)
      (fun x => spectralWeight (labelOf (SL(2,MAIS.O5SL2.F512)))
        (Subtype.val : Species (SL(2,MAIS.O5SL2.F512)) → _)
        (physicalCentered quadratic (p x))) = Measure.dirac ∅ := by
  have h (x : Ω) := actual_cutoff_empty MAIS.O5SL2.catalog_degree_SL2_F512 quadratic (p x)
  have he : keySet (1/200 : ℝ)
      (fun x => spectralWeight (labelOf (SL(2,MAIS.O5SL2.F512)))
        (Subtype.val : Species (SL(2,MAIS.O5SL2.F512)) → _)
        (physicalCentered quadratic (p x))) = fun _ => ∅ := funext h
  rw [law,he,Measure.map_const,measure_univ,one_smul]

end
end MAIS.O5Regular
#print axioms MAIS.O5Regular.SL2_F512_finite_cutoff_law
