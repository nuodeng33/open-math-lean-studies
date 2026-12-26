module

public import TensorFrontiers.TR10.Cubic.Normalize.Scale
import Mathlib.Tactic.Ring

/-! Projective labels and exclusion of collisions by normalized secants. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Set Filter Topology Matrix Module
open scoped Classical

namespace TensorFrontiers.TR10.Cubic.Normalize

variable {ι κ : Type} [Fintype κ] [DecidableEq κ]

variable {T : Cube ι} {p : κ → ι → ℂ} {c : κ → ℂ}

variable [Fintype ι]

theorem secant_identity (u v : ι → ℂ) (i j : ι) :
    (unitFactor (u-v) • (sq u - sq v)) i j =
    u i * unitize (u-v) j + unitize (u-v) i * v j := by
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, sq, unitize]
  ring

/-- A pair of colliding projective labels has a nonzero tangent vector
annihilated by the common affine normalizing coordinate. -/
theorem exclude_collision {w : ℕ → κ → ℂ} {q : ℕ → κ → ι → ℂ}
    (hr : Rigid T p c) (h : Tendsto (fun s => cubes (w s) (q s)) atTop (𝓝 T))
    (i j k : κ) (hi : Tendsto (fun s => q s i) atTop (𝓝 (p k)))
    (hj : Tendsto (fun s => q s j) atTop (𝓝 (p k)))
    (a : ι) (ha : p k a ≠ 0) (hs : ∀ᶠ s in atTop, q s i a = q s j a) :
    i = j := by
  by_contra hne
  obtain ⟨row, col, hreg⟩ := hr.full
  change (sample row col T).det ≠ 0 at hreg
  have he := eventual_regular h hreg
  let δ (s : ℕ) := q s i - q s j
  have hd : ∀ᶠ s in atTop, δ s ≠ 0 := by
    filter_upwards [he] with s hh
    exact sub_ne_zero.mpr fun hq => hne (distinct hh hq)
  obtain ⟨v, σ, hσ, hv, hlim⟩ := unit_subseq δ hd
  have hva : v a = 0 := by
    apply tendsto_nhds_unique (tendsto_pi_nhds.mp hlim a)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hσ.tendsto_atTop.eventually hs] with s hsa
    simp only [unitize, δ, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, hsa, sub_self, mul_zero]
  let Q (s : ℕ) := unitFactor (δ s) • (sq (q s i) - sq (q s j))
  have hQ : Tendsto (fun s => Q (σ s)) atTop
      (𝓝 fun a b => p k a * v b + v a * p k b) := by
    apply tendsto_pi_nhds.mpr
    intro x
    apply tendsto_pi_nhds.mpr
    intro y
    have hu := (tendsto_pi_nhds.mp hi x).comp hσ.tendsto_atTop
    have hw := (tendsto_pi_nhds.mp hj y).comp hσ.tendsto_atTop
    refine ((hu.mul (tendsto_pi_nhds.mp hlim y)).add
      ((tendsto_pi_nhds.mp hlim x).mul hw)).congr' ?_
    exact Eventually.of_forall fun s => (secant_identity (q (σ s) i) (q (σ s) j) x y).symm
  have hmem := fits_limit (h.comp hσ.tendsto_atTop) hreg hQ
    ((hσ.tendsto_atTop.eventually he).mono fun s hh =>
      (fits_sq hh i).sub_smul (fits_sq hh j) (unitFactor (δ (σ s))))
  obtain ⟨z, hz⟩ := hr.tangent k v hmem
  rw [hz, Pi.smul_apply, smul_eq_mul] at hva
  have hz0 := (mul_eq_zero.mp hva).resolve_right ha
  rw [hz, hz0, zero_smul, norm_zero] at hv
  exact zero_ne_one hv

theorem raw_labels (hr : Rigid T p c)
    {w : ℕ → κ → ℂ} {q : ℕ → κ → ι → ℂ}
    (h : Tendsto (fun s => cubes (w s) (q s)) atTop (𝓝 T)) :
    ∃ (u : ℕ → κ → ℂ) (A : ℕ → κ → ι → ℂ) (σ : κ → κ) (a : κ → ι),
      Tendsto (fun s => cubes (u s) (A s)) atTop (𝓝 T) ∧
      Tendsto A atTop (𝓝 (p ∘ σ)) ∧ (∀ k, p k (a k) ≠ 0) ∧
      ∀ᶠ s in atTop, ∀ j, A s j (a (σ j)) = p (σ j) (a (σ j)) := by
  obtain ⟨row, col, hreg⟩ := hr.full
  change (sample row col T).det ≠ 0 at hreg
  obtain ⟨u, B, v, hu, hB, hv⟩ := lifted h hreg
  choose σ b hb using fun j => hr.points (v j) (hv j) (limit_square hu hreg hB j)
  choose a ha using fun k => Function.ne_iff.mp (hr.nonzero k)
  have ha' (k : κ) : p k (a k) ≠ 0 := ha k
  have hbn (j : κ) : b j ≠ 0 := by
    intro he
    exact hv j (by rw [hb, he, zero_smul])
  let z (s : ℕ) (j : κ) := p (σ j) (a (σ j)) / B s j (a (σ j))
  have hden (j : κ) : v j (a (σ j)) ≠ 0 := by
    rw [hb, Pi.smul_apply, smul_eq_mul]
    exact mul_ne_zero (hbn j) (ha' _)
  have hd : ∀ᶠ s in atTop, ∀ j, B s j (a (σ j)) ≠ 0 :=
    eventually_all.mpr fun j =>
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hB j) (a (σ j))).eventually_ne (hden j)
  have hz : ∀ᶠ s in atTop, ∀ j, z s j ≠ 0 :=
    hd.mono fun _ hs j => div_ne_zero (ha' _) (hs j)
  refine ⟨fun s => adjusted (u s) (z s), fun s => scaled (B s) (z s), σ, a,
    scaled_limit hu z hz, ?_, ha', ?_⟩
  · apply tendsto_pi_nhds.mpr
    intro j
    have ht := tendsto_pi_nhds.mp hB j
    have he : p (σ j) (a (σ j)) / v j (a (σ j)) = (b j)⁻¹ := by
      apply (div_eq_iff (hden j)).mpr
      rw [hb, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ (hbn j)]
    have hl := ((tendsto_const_nhds (x := p (σ j) (a (σ j)))).div
      (tendsto_pi_nhds.mp ht (a (σ j))) (hden j)).smul ht
    rw [he, hb, inv_smul_smul₀ (hbn j)] at hl
    exact hl
  · filter_upwards [hd] with s hs
    intro j
    exact div_mul_cancel₀ _ (hs j)

end TensorFrontiers.TR10.Cubic.Normalize
