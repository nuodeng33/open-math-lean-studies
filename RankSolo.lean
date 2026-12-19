module

public import RankLaw

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ProbabilityTheory
open scoped NNReal RealInnerProductSpace
namespace Dictionary

variable {n m : ℕ} {v : ℝ≥0} {lam : ℝ} {μ : Measure (Ambient n)}


namespace Rank
variable {U V : Dict (Ambient n) m} {x y z : Code m} {C : Fin m → Code m}
  {s h e a B γ : ℝ}

open Sparse
open scoped Sparse
variable {π : Measure (Finset (Fin m))} {ν : Measure ℝ}
  [IsProbabilityMeasure π] [IsProbabilityMeasure ν]

theorem risk (hl : 0 < lam) (hν : Integrable (fun x => x^2) ν)
    (U V : Dict (Ambient n) m) (π : Measure (Finset (Fin m))) [IsProbabilityMeasure π] :
    Integrable (fun ω => loss lam (signal V ω) U) (joint π ν) ∧
    (∫ ω, loss lam (signal V ω) U ∂joint π ν) = objective lam (law V π ν) U := by
  have hx := (signal_meas V).aemeasurable (μ:=joint π ν)
  exact ⟨(integrable_map_measure (loss_datum U hl).aestronglyMeasurable hx).mp
    (integrable_loss hl (signal_moment V π hν) U),
    (integral_map hx (loss_datum U hl).aestronglyMeasurable).symm⟩

theorem risk_truth (hl : 0 < lam) (hν : Integrable (fun x => x^2) ν) (hpos : ∀ᵐ x ∂ν, 0 ≤ x)
    (V : Dict (Ambient n) m) (π : Measure (Finset (Fin m))) [IsProbabilityMeasure π] :
    objective lam (law V π ν) V ≤ lam * budget π ν := by
  obtain ⟨hi,he⟩ := risk hl hν V V π
  obtain ⟨hm,hm'⟩ := mass_int π hν
  rw [← he,← hm',← integral_const_mul]
  refine integral_mono_ae hi (hm.const_mul _) ?_
  filter_upwards [active_pos π hpos] with ω hω
  refine (loss_le hl hω).trans_eq ?_
  simp [cost,signal_eq]

def err (lam B γ a : ℝ) := ((2 : ℕ) : ℝ)*Real.sqrt (lam*B/γ)/a
def height (B γ a : ℝ) := ((2 : ℕ) : ℝ)*B/(a*γ)

theorem solo_exists (hl : 0 < lam) (hν : Integrable (fun x => x^2) ν)
    (ha : 0 < a) (hB : 0 < B) (hγ : 0 < γ)
    (hu : objective lam (law V π ν) U ≤ lam * B)
    (i : Fin m) (hsolo : γ ≤ π.real {{i}} * ν.real (Ici a)) :
    ∃ t, a ≤ t ∧ loss lam (t • (V i:Ambient n)) U ≤ 2*lam*B/γ := by
  by_contra! hn
  let A := select {i} (Ici a)
  have hm : MeasurableSet A := select_meas _ measurableSet_Ici
  obtain ⟨hi,he⟩ := risk hl hν U V π
  have hb : γ ≤ (joint π ν).real A := by simpa [A,select_mass] using hsolo
  have hh : (∫ ω, A.indicator (fun _ => 2*lam*B/γ) ω ∂joint π ν) ≤
      ∫ ω, loss lam (signal V ω) U ∂joint π ν := by
    apply integral_mono ((integrable_const _).indicator hm) hi
    intro ω
    by_cases hw : ω ∈ A
    · rw [indicator_of_mem hw]
      have ht : a ≤ ω.2 i := selected hw i (Finset.mem_singleton_self _)
      have hs : ω.1 = {i} := hw.1
      simpa [signal,hs] using (hn _ ht).le
    rw [indicator_of_notMem hw]
    exact loss_nonneg hl
  rw [integral_indicator_const _ hm,smul_eq_mul,he] at hh
  have h := (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ 2*lam*B/γ)).trans (hh.trans hu)
  rw [mul_div_cancel₀ _ hγ.ne'] at h
  nlinarith

theorem normalized (hl : 0 < lam) (ha : 0 < a) (hB : 0 < B) (hγ : 0 < γ)
    (i : Fin m) {t : ℝ} (ht : a ≤ t)
    (hu : loss lam (t • (V i:Ambient n)) U ≤ 2*lam*B/γ) :
    ∃ z, 0 ≤ z ∧ mass z ≤ height B γ a ∧ ‖(V i:Ambient n)-fit U z‖ ≤ err lam B γ a := by
  obtain ⟨z,hz⟩ := min_exists hl (t • (V i:Ambient n)) U
  have ht' := ha.trans_le ht
  rw [← hz.2,cost] at hu
  refine ⟨t⁻¹ • z,fun i => mul_nonneg (inv_pos.mpr ht').le (hz.1 i),?_,?_⟩
  · rw [show mass (t⁻¹ • z) = t⁻¹ * mass z from map_smul (total m) _ _,
      inv_mul_le_iff₀ ht']
    have hx : lam * mass z ≤ 2*lam*B/γ := by linarith [sq_nonneg ‖t • (V i:Ambient n)-fit U z‖]
    have h₁ : mass z ≤ a * height B γ a := by
      apply le_of_mul_le_mul_left _ hl
      unfold height
      refine hx.trans_eq ?_
      field_simp <;> norm_num
    exact h₁.trans (mul_le_mul_of_nonneg_right ht (by unfold height; positivity))
  rw [show fit U (t⁻¹ • z) = t⁻¹ • fit U z from map_smul (synth U) _ _,
    show (V i:Ambient n) - t⁻¹ • fit U z = t⁻¹ • (t • (V i:Ambient n) - fit U z) by
      rw [smul_sub,inv_smul_smul₀ ht'.ne'],norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht'),
    inv_mul_le_iff₀ ht']
  apply le_trans _ (mul_le_mul_of_nonneg_right ht (by unfold err; positivity))
  rw [err,mul_div_cancel₀ _ ha.ne']
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  rw [show 2*lam*B/γ = 2*(lam*B/γ) by ring] at hu
  nlinarith [mul_nonneg hl.le (mass_nonneg hz.1)]

theorem columns (hl : 0 < lam) (hν : Integrable (fun x => x^2) ν)
    (ha : 0 < a) (hB : 0 < B) (hγ : 0 < γ)
    (hu : objective lam (law V π ν) U ≤ lam * B)
    (hsolo : ∀ i : Fin m, γ ≤ π.real {{i}} * ν.real (Ici a)) :
    ∃ C, Columns V U C (err lam B γ a) (height B γ a) := by
  have hh (i : Fin m) := (solo_exists hl hν ha hB hγ hu i (hsolo i)).elim
    (fun _ ht => normalized hl ha hB hγ i ht.1 ht.2)
  choose C hC using hh
  exact ⟨C,fun i => (hC i).1,fun i => (hC i).2.1,fun i => (hC i).2.2⟩

end Rank
end Dictionary
