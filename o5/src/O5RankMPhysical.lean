module

public import O5RankM
public import O5ExactCutoff

@[expose] public section

/-! The general-width bound for both true centered activations. The
dimension counted is the span of physical centered readouts, not the
number of independent inputs or an asserted matrix rank. -/
open Set Finset CategoryTheory MAIS.SelectionSupport MAIS.SelectionNonzeroLimit MAIS.SelectionRadial
open scoped InnerProductSpace
namespace MAIS.O5Regular
noncomputable section
variable {G I : Type} [Group G] [Fintype G] [Fintype I]

def finiteOuter (u : I → G → G → ℝ) (w : I → G → ℝ) : LogitTable G :=
  fun a b c => ∑ i, u i a b * w i c

set_option maxHeartbeats 1000000 in
theorem true_rankM_bound (V : FDRep ℂ G) [Simple V]
    (u : I → G → G → ℝ) (w : I → G → ℝ) :
    ‖characterPairing (finiteOuter u w) V.character‖ ≤
      Real.sqrt (Fintype.card I : ℝ) * logitNorm (finiteOuter u w) /
        (Module.finrank ℂ V : ℝ) := by
  classical
  let U := Submodule.span ℂ (Set.range fun i => readoutVec (w i))
  let z (a b : G) : U :=
    ⟨∑ i, (u i a b : ℂ) • readoutVec (w i),
      Submodule.sum_mem U fun i _ => Submodule.smul_mem U _ (Submodule.subset_span ⟨i,rfl⟩)⟩
  have hz (a b c : G) : ((z a b : U) : Signal G) c = (finiteOuter u w a b c : ℂ) := by
    let P : Signal G →ₗ[ℂ] ℂ := PiLp.projₗ 2 (fun _ : G => ℂ) c
    have h := map_sum P (fun i => (u i a b : ℂ) • readoutVec (w i)) Finset.univ
    simp only [map_smul,smul_eq_mul] at h
    let Q := ∑ i : I, (u i a b : ℂ) * (w i c : ℂ)
    change P (∑ i, (u i a b : ℂ) • readoutVec (w i)) = Q at h
    change P (∑ i, (u i a b : ℂ) • readoutVec (w i)) = _
    rw [h,finiteOuter,Complex.ofReal_sum]
    simp only [Q,Complex.ofReal_mul]
  have hn : complexNorm (fun a b c => (z a b : Signal G) c) =
      logitNorm (finiteOuter u w) := by
    unfold complexNorm logitNorm
    simp only [hz,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have hp : complexPair (fun a b c => (z a b : Signal G) c) V.character =
      characterPairing (finiteOuter u w) V.character := by
    simp [complexPair,characterPairing,hz]
  have hD : Module.finrank ℂ U ≤ Fintype.card I :=
    finrank_range_le_card (R:=ℂ) (fun i => readoutVec (w i))
  have H := complex_row_bound V U z
  rw [hp,hn] at H
  have hn₀ : 0 ≤ logitNorm (finiteOuter u w) := Real.sqrt_nonneg _
  have hD' := Real.sqrt_le_sqrt (show (Module.finrank ℂ U : ℝ) ≤ (Fintype.card I : ℝ) by exact_mod_cast hD)
  exact H.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hD' hn₀) (Nat.cast_nonneg _))

omit [Group G] in
theorem center_finiteOuter (u : I → ℝ) (w : I → G → ℝ) (c : G) :
    MAIS.Decay.center (fun q => ∑ i, u i * w i q) c =
      ∑ i, u i * MAIS.Decay.center (w i) c := by
  unfold MAIS.Decay.center MAIS.Decay.mean
  have h : (∑ z, ∑ i, u i * w i z) / (Fintype.card G : ℝ) =
      ∑ i, u i * ((∑ z, w i z)/(Fintype.card G : ℝ)) := by
    rw [Finset.sum_comm,Finset.sum_div]
    simp only [← Finset.mul_sum,mul_div_assoc]
  rw [h,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

variable [DecidableEq G]

omit [Group G] [DecidableEq G] in
theorem physical_finiteOuter (activation : Bool) (p : Params I G) :
    physicalCentered activation p =
      finiteOuter (fun i a b => if activation then (p.1 i a+p.2.1 i b)^2 else max 0 (p.1 i a+p.2.1 i b))
        (fun i => MAIS.Decay.center (p.2.2 i)) := by
  funext a b c
  cases activation
  · have h : rawLogits p a b = fun z => ∑ i, max 0 (p.1 i a+p.2.1 i b) * p.2.2 i z := by
      funext z
      exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
    simp only [physicalCentered,Bool.false_eq_true,if_false,centeredLogits,h,finiteOuter]
    exact center_finiteOuter _ _ _
  · simp only [physicalCentered,if_true,quadraticCentered,finiteOuter]
    exact center_finiteOuter _ _ _

theorem physical_rankM_bound (activation : Bool) (p : Params I G) (i : Species G) :
    ‖characterPairing (physicalCentered activation p) i.val‖ ≤
      Real.sqrt (Fintype.card I : ℝ) * logitNorm (physicalCentered activation p) / (dim G i.val : ℝ) := by
  obtain ⟨V,hV,hC⟩ := ((chars_iff G i.val).mp i.2).1
  letI := hV
  rw [physical_finiteOuter,dim_correct G i.2 V hV hC,← hC]
  exact true_rankM_bound V _ _

end
end MAIS.O5Regular
#print axioms MAIS.O5Regular.physical_rankM_bound
