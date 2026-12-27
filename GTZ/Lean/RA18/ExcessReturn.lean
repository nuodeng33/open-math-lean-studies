module

public import RA18.ExcessData
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! Lifting a perturbed weighted frame back to the original row model. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Excess
open Matrix Finset Filter Topology Universal
open scoped Classical
variable {ι : Type} [Fintype ι] {r : ℕ}
    {A : Matrix ι (Fin r) ℝ} {w : ι → ℝ}


variable {T : Finset (Finset ι)}

def restore (U : Matrix ι (Fin r) ℝ) (w : ι → ℝ) : Matrix ι (Fin r) ℝ :=
  of fun i k => U i k / Real.sqrt (w i)

omit [Fintype ι] in
theorem scaled_restore (U : Matrix ι (Fin r) ℝ) (hw : ∀ i, 0 < w i) :
    scaled (restore U w) w = U := by
  ext i k
  simp only [scaled,restore,of_apply]
  have h := Real.sqrt_pos.mpr (hw i)
  field_simp

omit [Fintype ι] in
theorem restore_scaled (A : Matrix ι (Fin r) ℝ) (hw : ∀ i, 0 < w i) :
    restore (scaled A w) w = A := by
  ext i k
  simp only [scaled,restore,of_apply]
  have h := Real.sqrt_pos.mpr (hw i)
  field_simp

omit [Fintype ι] in
theorem return_to {U : ℝ → Matrix ι (Fin r) ℝ} {v : ℝ → ι → ℝ}
    (hw : ∀ i, 0 < w i) (hu : Tendsto U (𝓝 0) (𝓝 (scaled A w)))
    (hv : Tendsto v (𝓝 0) (𝓝 w)) :
    Tendsto (fun s => (restore (U s) (v s),v s)) (𝓝 0) (𝓝 (A,w)) := by
  have hr : Tendsto (fun s => restore (U s) (v s)) (𝓝 0)
      (𝓝 (restore (scaled A w) w)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro k
    exact (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hu i) k).div
      (tendsto_pi_nhds.mp hv i).sqrt (Real.sqrt_pos.mpr (hw i)).ne'
  rw [restore_scaled A hw] at hr
  exact hr.prodMk_nhds hv

theorem Local.limit (hm : Local T A w)
    {U : ℝ → Matrix ι (Fin r) ℝ} {v : ℝ → ι → ℝ}
    (hu : Tendsto U (𝓝 0) (𝓝 (scaled A w))) (hv : Tendsto v (𝓝 0) (𝓝 w))
    (hs : ∀ᶠ s : ℝ in 𝓝[>] (0:ℝ), (∀ i, 0 < v s i) →
      ∀ S : T, ∃ f c, Test (restore (U s) (v s)) (v s) S.val f c) :
    ∀ᶠ s : ℝ in 𝓝[>] (0:ℝ), (∑ i, w i) ≤ ∑ i, v s i := by
  have h := (return_to hm.pos hu hv).mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  filter_upwards [h.eventually (regular hm.full hm.pos),h.eventually hm.fence,hs]
    with s hd hf hh
  exact hf (fun S hS => by
    obtain ⟨f,c,hc⟩ := hh hd.2 ⟨S,hS⟩
    exact hc.loses (hm.rank S hS) hd.1 hd.2)

end RA18.Weight.Excess
