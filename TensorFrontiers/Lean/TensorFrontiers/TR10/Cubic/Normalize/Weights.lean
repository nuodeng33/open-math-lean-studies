module

public import TensorFrontiers.TR10.Cubic.Normalize.Collision

/-! Projectivizing the weights together with the constant coordinate identifies the unique limiting relation. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Set Filter Topology Matrix Module
open scoped Classical

namespace TensorFrontiers.TR10.Cubic.Normalize

variable {ι κ : Type} [Fintype κ] [DecidableEq κ]

variable {T : Cube ι} {p : κ → ι → ℂ} {c : κ → ℂ}

omit [DecidableEq κ] in
theorem cubes_perm (e : Equiv.Perm κ) (w : κ → ℂ) (A : κ → ι → ℂ) :
    cubes (w ∘ e) (A ∘ e) = cubes w A := by
  funext i j k
  exact Equiv.sum_comp e (fun a => w a * A a i * A a j * A a k)

theorem matched [Fintype ι] (hr : Rigid T p c) {w : ℕ → κ → ℂ} {q : ℕ → κ → ι → ℂ}
    (h : Tendsto (fun s => cubes (w s) (q s)) atTop (𝓝 T)) :
    ∃ (u : ℕ → κ → ℂ) (A : ℕ → κ → ι → ℂ),
      Tendsto (fun s => cubes (u s) (A s)) atTop (𝓝 T) ∧ Tendsto A atTop (𝓝 p) := by
  obtain ⟨u, A, σ, a, hu, hA, ha, hnorm⟩ := raw_labels hr h
  have hσ : Function.Injective σ := by
    intro i j hij
    have hlim := tendsto_pi_nhds.mp hA i
    change Tendsto (fun s => A s i) atTop (𝓝 (p (σ i))) at hlim
    rw [hij] at hlim
    refine exclude_collision hr hu i j (σ j) hlim (tendsto_pi_nhds.mp hA j)
      (a (σ j)) (ha _) ?_
    filter_upwards [hnorm] with s hs
    have he := hs i
    rw [hij] at he
    exact he.trans (hs j).symm
  let e := Equiv.ofBijective σ ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hσ, rfl⟩)
  refine ⟨fun s => u s ∘ e.symm, fun s => A s ∘ e.symm, ?_, ?_⟩
  · exact hu.congr' (Eventually.of_forall fun s => (cubes_perm _ _ _).symm)
  apply tendsto_pi_nhds.mpr
  intro j
  have he := tendsto_pi_nhds.mp hA (e.symm j)
  change Tendsto (fun s => A s (e.symm j)) atTop (𝓝 (p (e (e.symm j)))) at he
  rw [e.apply_symm_apply] at he
  exact he

omit [DecidableEq κ] in
theorem weight_smul (a : ℂ) (w : κ → ℂ) (A : κ → ι → ℂ) :
    cubes (a • w) A = a • cubes w A := by
  funext i j k
  simp only [cubes, tri, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

omit [DecidableEq κ] in
theorem cubes_cont : Continuous (fun x : (κ → ℂ) × (κ → ι → ℂ) => cubes x.1 x.2) := by
  unfold cubes tri
  fun_prop

def homogenize (w : κ → ℂ) : (κ → ℂ) × ℂ := (w, 1)

omit [Fintype κ] [DecidableEq κ] in
theorem homogenize_ne (w : κ → ℂ) : homogenize w ≠ 0 :=
  fun he => one_ne_zero (congrArg Prod.snd he : (1 : ℂ) = 0)

theorem escape_of_matched (hr : Rigid T p c) {w : ℕ → κ → ℂ} {q : ℕ → κ → ι → ℂ}
    (h : Tendsto (fun s => cubes (w s) (q s)) atTop (𝓝 T))
    (hq : Tendsto q atTop (𝓝 p)) : Nonempty (Escape T p c) := by
  obtain ⟨y, σ, hσ, hy, hlim⟩ := unit_subseq (fun s => homogenize (w s))
    (Eventually.of_forall fun _ => homogenize_ne _)
  let μ (s : ℕ) := unitFactor (homogenize (w (σ s)))
  have hz (s : ℕ) : μ s ≠ 0 := unitFactor_ne (homogenize_ne _)
  have hμ : Tendsto μ atTop (𝓝 y.2) := by
    have hh := (continuous_snd.tendsto y).comp hlim
    refine hh.congr' (Eventually.of_forall fun s => ?_)
    change μ s * 1 = _
    exact mul_one _
  have hw : Tendsto (fun s => μ s • w (σ s)) atTop (𝓝 y.1) :=
    (continuous_fst.tendsto y).comp hlim
  have hp := hq.comp hσ.tendsto_atTop
  have hfull : cubes y.1 p = y.2 • T := by
    apply tendsto_nhds_unique ((cubes_cont.tendsto _).comp (hw.prodMk_nhds hp))
    refine (hμ.smul (h.comp hσ.tendsto_atTop)).congr' ?_
    exact Eventually.of_forall fun s => (weight_smul _ _ _).symm
  have hy0 : y.2 = 0 := by
    by_contra hn
    apply hr.outside (y.2⁻¹ • y.1)
    rw [weight_smul, hfull, inv_smul_smul₀ hn]
  have hrel : cubes y.1 p = 0 := by rw [hfull, hy0, zero_smul]
  obtain ⟨a, ha⟩ := hr.unique _ hrel
  have han : a ≠ 0 := by
    intro h0
    have he : y = 0 := Prod.ext (by rw [ha, h0, zero_smul]; rfl) hy0
    rw [he, norm_zero] at hy
    exact zero_ne_one hy
  let ε (s : ℕ) := a⁻¹ * μ s
  have hε (s : ℕ) : ε s ≠ 0 := mul_ne_zero (inv_ne_zero han) (hz s)
  refine ⟨⟨q ∘ σ, fun s => ε s • w (σ s), ε, hp, ?_, ?_, hε, ?_⟩⟩
  · have ht := (tendsto_const_nhds (x := a⁻¹)).smul hw
    rw [ha, inv_smul_smul₀ han] at ht
    exact ht.congr' (Eventually.of_forall fun s => smul_smul _ _ _)
  · have ht := (tendsto_const_nhds (x := a⁻¹)).mul hμ
    rwa [hy0, mul_zero] at ht
  · refine (h.comp hσ.tendsto_atTop).congr' ?_
    refine Eventually.of_forall fun s => ?_
    dsimp only [Function.comp_apply]
    rw [weight_smul, inv_smul_smul₀ (hε s)]

end TensorFrontiers.TR10.Cubic.Normalize
