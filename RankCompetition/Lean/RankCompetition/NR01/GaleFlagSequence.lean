module

public import RankCompetition.NR01.GaleFlagAssign

/-!
# Pointwise convergence from control on the coordinate vectors
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Gale.Flag

open RankCompetition.NR01.Odd Filter Topology

variable {V W : Submodule ℝ E} {S : Finset (Fin 9)} {A B : E ≃ₗ[ℝ] E}

def Close (ε : ℝ) (A : E ≃ₗ[ℝ] E) :=
  ∀ i : Fin 9, dist (A (Pi.single i 1)) (Pi.single i 1) < ε

theorem close_id {ε : ℝ} (h : 0 < ε) : Close ε (LinearEquiv.refl ℝ E) :=
  fun _ => by simpa using h

theorem close_stable (ε : ℝ) : Stable (fun A _ => Close ε A) := by
  intro A _ h i j hij
  unfold Close
  rw [eventually_all]
  intro k
  have he := (shear_tendsto hij (A (Pi.single k 1))).dist
    (tendsto_const_nhds (x := (Pi.single k 1 : E)))
  exact he.eventually (gt_mem_nhds (h k))

def radius (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)

theorem radius_pos (n : ℕ) : 0 < radius n := by unfold radius;positivity

theorem radius_zero : Tendsto radius atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem close_convergence {F : ℕ → E ≃ₗ[ℝ] E}
    (h : ∀ n, Close (radius n) (F n)) (x : E) :
    Tendsto (fun n => F n x) atTop (𝓝 x) := by
  have hs (i : Fin 9) : Tendsto (fun n => F n (Pi.single i 1)) atTop (𝓝 (Pi.single i 1)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => (h n i).le) radius_zero
  have ht (i : Fin 9) : Tendsto (fun n => F n (Pi.single i (x i))) atTop
      (𝓝 (Pi.single i (x i))) := by
    have he : (Pi.single i (x i) : E) = x i • (Pi.single i 1 : E) := by
      rw [← Pi.single_smul]
      simp
    simp only [he,map_smul]
    exact (hs i).const_smul (x i)
  have hsum := tendsto_finsetSum (s := (univ : Finset (Fin 9))) (fun i _ => ht i)
  simp only [← map_sum,Finset.univ_sum_single] at hsum
  exact hsum

theorem perturb (hV : finrank ℝ V = 6) (hW : finrank ℝ W = 6)
    (h : Perp V ≤ W) : Nonempty (Perturbation V W) := by
  have hex (n : ℕ) : ∃ A B, (Paired A B ∧ Close (radius n) A ∧ Close (radius n) B) ∧
      General (V.map A.toLinearMap) ∧ General (W.map B.toLinearMap) := by
    have hg := close_stable (radius n)
    apply (paired_stable.both (hg.both hg.swap)).simultaneous _ hV hW
    have hi := close_id (radius_pos n)
    exact ⟨_,_,fun _ _ => rfl,hi,hi⟩
  choose A B hab hl hr using hex
  exact ⟨⟨A,B,fun n => (hab n).1,close_convergence (fun n => (hab n).2.1),
    close_convergence (fun n => (hab n).2.2),hl,hr,fun n => (hab n).1.flag h⟩⟩


end RankCompetition.NR01.Gale.Flag
