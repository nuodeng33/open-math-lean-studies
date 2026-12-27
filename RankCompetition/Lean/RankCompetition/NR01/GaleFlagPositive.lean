module

public import RankCompetition.NR01.GaleFlagSequence

/-!
# Approximating nonnegative lifts by strictly positive lifts
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Gale.Flag

open RankCompetition.NR01.Odd Filter Topology

variable {V W : Submodule ℝ E} {S : Finset (Fin 9)} {A B : E ≃ₗ[ℝ] E}

variable {F : ℕ → E ≃ₗ[ℝ] E} {u x : E}

def Positive (x : E) : Prop := ∀ i, 0 < x i

theorem eventually_pos (h : Tendsto (fun n => F n u) atTop (𝓝 u)) (hu : Positive u) :
    ∀ᶠ n in atTop, Positive (F n u) := by
  unfold Positive
  rw [eventually_all]
  exact fun i => (tendsto_pi_nhds.mp h i).eventually (lt_mem_nhds (hu i))

theorem coefficients (hF : ∀ z, Tendsto (fun n => F n z) atTop (𝓝 z))
    (hu : Positive u) (hx : ∀ i, 0 ≤ x i) :
    ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧ ∀ n, 0 < r n ∧
      (Positive (F n u) → Positive (F n (x + r n • u))) := by
  let err (n : ℕ) (i : Fin 9) := |F n x i - x i| / F n u i
  let r (n : ℕ) := radius n + ∑ i, |err n i|
  have ht (i : Fin 9) : Tendsto (fun n => |err n i|) atTop (𝓝 0) := by
    have hu' := tendsto_pi_nhds.mp (hF u) i
    have hx' := tendsto_pi_nhds.mp (hF x) i
    have he := ((hx'.sub_const (x i)).abs.div hu' (hu i).ne').abs
    simpa [err] using he
  have hs : Tendsto (fun n => ∑ i, |err n i|) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (s := (univ : Finset (Fin 9))) (fun i _ => ht i)
  refine ⟨r,by simpa [r] using radius_zero.add hs,?_⟩
  intro n
  refine ⟨add_pos_of_pos_of_nonneg (radius_pos n) (sum_nonneg fun i _ => abs_nonneg _),?_⟩
  intro hpos i
  have hbound : err n i < r n :=
    lt_of_le_of_lt ((le_abs_self _).trans
      (single_le_sum (f := fun k => |err n k|) (fun k _ => abs_nonneg _) (mem_univ i)))
      (lt_add_of_pos_left _ (radius_pos n))
  have he := (div_lt_iff₀ (hpos i)).mp hbound
  rw [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  linarith [neg_le_abs (F n x i - x i),hx i]

theorem approx_one (hF : ∀ z, Tendsto (fun n => F n z) atTop (𝓝 z))
    (hu : u ∈ V) (hu' : Positive u) (hp : ∀ n, Positive (F n u))
    (hx : x ∈ V) (hx' : ∀ i, 0 ≤ x i) :
    ∃ v : ℕ → E, (∀ n, v n ∈ V.map (F n).toLinearMap ∧ Positive (v n)) ∧
      Tendsto v atTop (𝓝 x) := by
  obtain ⟨r,hr,he⟩ := coefficients hF hu' hx'
  refine ⟨fun n => F n (x + r n • u),fun n =>
    ⟨Submodule.mem_map.mpr ⟨_,V.add_mem hx (V.smul_mem _ hu),rfl⟩,(he n).2 (hp n)⟩,?_⟩
  simpa [map_smul] using (hF x).add (hr.smul (hF u))


end RankCompetition.NR01.Gale.Flag
