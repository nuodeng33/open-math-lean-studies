module

public import TensorFrontiers.TR10.Cubic.Normalize.Flatten

/-! A converging sequence of row combinations stays in the row span under the minor hypothesis. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Set Filter Topology Matrix Module
open scoped Classical

namespace TensorFrontiers.TR10.Cubic.Normalize

variable {ι κ : Type} [Fintype κ] [DecidableEq κ]

variable {row : κ → ι} {col : κ → ι × ι} {T : Cube ι}
  {V : ℕ → Cube ι} {Q : ℕ → ι → ι → ℂ} {U : ι → ι → ℂ}

omit [Fintype κ] [DecidableEq κ] in
theorem sample_lim (row : κ → ι) (col : κ → ι × ι) (h : Tendsto V atTop (𝓝 T)) :
    Tendsto (fun s => sample row col (V s)) atTop (𝓝 (sample row col T)) :=
  tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun _ =>
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h (row i)) _) _

theorem eventual_regular (h : Tendsto V atTop (𝓝 T)) (hr : (sample row col T).det ≠ 0) :
    ∀ᶠ s in atTop, (sample row col (V s)).det ≠ 0 :=
  ((continuous_id.matrix_det.tendsto _).comp (sample_lim _ _ h)).eventually_ne hr

theorem inverse_lim (h : Tendsto V atTop (𝓝 T)) (hr : (sample row col T).det ≠ 0) :
    Tendsto (fun s => (sample row col (V s))⁻¹) atTop (𝓝 (sample row col T)⁻¹) := by
  have ht : ContinuousAt Ring.inverse (sample row col T).det := by
    rw [show (Ring.inverse : ℂ → ℂ) = Inv.inv by funext z; exact Ring.inverse_eq_inv z]
    exact tendsto_id.inv₀ hr
  exact (continuousAt_matrix_inv _ ht).tendsto.comp (sample_lim _ _ h)

theorem fits_limit (h : Tendsto V atTop (𝓝 T)) (hr : (sample row col T).det ≠ 0)
    (hq : Tendsto Q atTop (𝓝 U)) (hf : ∀ᶠ s in atTop, fits row (V s) (Q s)) :
    U ∈ Submodule.span ℂ (Set.range T) := by
  have ha : Tendsto (fun s => restrict col (Q s)) atTop (𝓝 (restrict col U)) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hq _) _
  have hc : Continuous (fun x : (κ → ℂ) × Matrix κ κ ℂ => x.1 ᵥ* x.2) :=
    continuous_fst.matrix_vecMul continuous_snd
  have hh := (hc.tendsto _).comp (ha.prodMk_nhds (inverse_lim h hr))
  refine fits.mem (row := row) ⟨restrict col U ᵥ* (sample row col T)⁻¹, ?_⟩
  intro a b
  have hs : Tendsto (fun s => slices row (V s) a b) atTop (𝓝 (slices row T a b)) :=
    tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mp
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h (row j)) a) b
  have hd : Continuous (fun x : (κ → ℂ) × (κ → ℂ) => x.1 ⬝ᵥ x.2) :=
    continuous_fst.dotProduct continuous_snd
  apply tendsto_nhds_unique (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hq a) b)
  refine ((hd.tendsto _).comp (hh.prodMk_nhds hs)).congr' ?_
  filter_upwards [hf, eventual_regular h hr] with s hfs hrs
  exact (hfs.recover hrs a b).symm

theorem limit_square {w : ℕ → κ → ℂ} {q : ℕ → κ → ι → ℂ} {p : κ → ι → ℂ}
    (h : Tendsto (fun s => cubes (w s) (q s)) atTop (𝓝 T))
    (hr : (sample row col T).det ≠ 0) (hq : Tendsto q atTop (𝓝 p)) (j : κ) :
    sq (p j) ∈ Submodule.span ℂ (Set.range T) := by
  have hc : Continuous (sq (ι := ι)) := by unfold sq; fun_prop
  exact fits_limit h hr ((hc.tendsto _).comp (tendsto_pi_nhds.mp hq j))
    ((eventual_regular h hr).mono fun _ ht => fits_sq ht j)

end TensorFrontiers.TR10.Cubic.Normalize
