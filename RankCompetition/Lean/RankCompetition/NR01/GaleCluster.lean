module

public import RankCompetition.NR01.GaleFlagPartner
public import RankCompetition.NR01.GaleFlagPair

/-!
Normalize in the original space before taking a convergent subsequence. This keeps the limiting representative nonzero without a bound on the inverse coordinate changes.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Gale.Flag

open RankCompetition.NR01.Odd Odd.Slice Filter Topology

variable {V W : Submodule ℝ E} {x y u v c b z : E}

theorem varies {A : ℕ → E ≃ₗ[ℝ] E} {f : ℕ → E}
    (hA : ∀ y, Tendsto (fun m => A m y) atTop (𝓝 y))
    (hf : Tendsto f atTop (𝓝 x)) :
    Tendsto (fun m => A m (f m)) atTop (𝓝 x) := by
  let e (i : Fin 9) : E := Pi.single i 1
  have expand (z : E) : (∑ i : Fin 9, z i • e i) = z := by
    ext j
    rw [Finset.sum_apply,Finset.sum_eq_single j]
    · simp [e]
    · intro i _ h
      simp [e,Ne.symm h]
    simp
  have he (m) : A m (f m) = ∑ i : Fin 9, f m i • A m (e i) := by
    conv_lhs => rw [← expand (f m)]
    rw [map_sum]
    exact sum_congr rfl fun _ _ => map_smul _ _ _
  simp_rw [he]
  have ht := tendsto_finsetSum (s := (univ : Finset (Fin 9)))
    (fun i _ => (tendsto_pi_nhds.mp hf i).smul (hA (e i)))
  rwa [expand] at ht

def Sample (V : Submodule ℝ E) (u v : E) (S : Finset (Fin 9)) (A : E ≃ₗ[ℝ] E)
    (t : ℝ) :=
  ∃ x ∈ V, x ≠ 0 ∧ (∀ i, 0 ≤ A x i) ∧ support (A x) ⊆ S ∧ weight v x ≤ t * weight u x

def Shadowed (V : Submodule ℝ E) (v : E) (S : Finset (Fin 9)) :=
  ∃ x ∈ V, x ≠ 0 ∧ (∀ i, 0 ≤ x i) ∧ support x ⊆ S ∧ weight v x ≤ 0

variable {S : Finset (Fin 9)} {A : E ≃ₗ[ℝ] E} {t : ℝ}

theorem Sample.unit (h : Sample V u v S A t) :
    ∃ x ∈ V, x ∈ Metric.sphere (0 : E) 1 ∧ (∀ i, 0 ≤ A x i) ∧
      support (A x) ⊆ S ∧ weight v x ≤ t * weight u x := by
  obtain ⟨x,hx,hn,hp,hs,he⟩ := h
  have hq := norm_pos_iff.mpr hn
  refine ⟨‖x‖⁻¹ • x,V.smul_mem _ hx,?_,?_,?_,?_⟩
  · rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hq),
      inv_mul_cancel₀ hq.ne']
  · rw [map_smul]
    exact fun i => mul_nonneg (inv_pos.mpr hq).le (hp i)
  · intro i hi
    rw [map_smul,mem_support,Pi.smul_apply,smul_eq_mul] at hi
    exact hs (mem_support.mpr (mul_ne_zero_iff.mp hi).2)
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_left_comm t]
  exact mul_le_mul_of_nonneg_left he (inv_pos.mpr hq).le

end RankCompetition.NR01.Gale.Flag
