module

public import RankCompetition.NR01.GaleFlagApprox
public import RankCompetition.NR01.OddDual

/-!
# Application to a pair of complementary five-dimensional affine slices
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Gale.Flag

open RankCompetition.NR01.Odd Filter Topology

variable {V W : Submodule ℝ E} {S : Finset (Fin 9)} {A B : E ≃ₗ[ℝ] E}

theorem tends_weight {X Y : ℕ → E} {x y : E}
    (hx : Tendsto X atTop (𝓝 x)) (hy : Tendsto Y atTop (𝓝 y)) :
    Tendsto (fun n => Slice.weight (X n) (Y n)) atTop (𝓝 (Slice.weight x y)) := by
  simp only [Slice.weight_apply]
  exact tendsto_finsetSum _ fun i _ =>
    (tendsto_pi_nhds.mp hx i).mul (tendsto_pi_nhds.mp hy i)

variable {n : ℕ} [NeZero n] (p : Pair n 9)

theorem complementary (hn : 3 ≤ n) (hd : finrank ℝ p.dir = 5)
    (he : finrank ℝ p.flip.dir = 5) : Perp p.space ≤ p.flip.space := by
  have hr : 9 + 3 ≤ finrank ℝ p.flip.space + finrank ℝ p.flip.flip.space := by
    rw [Pair.flip_flip,← p.mass_dim hn,← p.flip.mass_dim hn,hd,he]
  intro x hx
  apply p.flip.opposite_kernel hr
  apply LinearMap.mem_ker.mpr
  funext i
  rw [p.flip.image_apply,Pi.zero_apply]
  have hh : Slice.weight x (p.H i) = 0 := hx _ (p.H_mem i)
  rw [← hh,Slice.weight_apply]
  exact sum_congr rfl fun k _ => mul_comm (p.H i k) (x k)

theorem pair_approx (hn : 3 ≤ n) (hd : finrank ℝ p.dir = 5)
    (he : finrank ℝ p.flip.dir = 5) :
    ∃ P : Perturbation p.space p.flip.space, ∃ H U : ℕ → Fin n → E,
      (∀ m j, H m j ∈ p.space.map (P.A m).toLinearMap ∧ Positive (H m j)) ∧
      (∀ m i, U m i ∈ p.flip.space.map (P.B m).toLinearMap ∧ Positive (U m i)) ∧
      (∀ j, Tendsto (fun m => H m j) atTop (𝓝 (p.H j))) ∧
      (∀ i, Tendsto (fun m => U m i) atTop (𝓝 (p.U i))) ∧
      ∀ i j, Tendsto (fun m => Slice.weight (U m i) (H m j)) atTop (𝓝 (Gon.G i j)) := by
  have hV : finrank ℝ p.space = 6 := by rw [← p.mass_dim hn,hd]
  have hW : finrank ℝ p.flip.space = 6 := by rw [← p.flip.mass_dim hn,he]
  obtain ⟨P⟩ := perturb hV hW (complementary p hn hd he)
  obtain ⟨k,H,U,hH,hU,th,tu⟩ := P.approx p.base_mem p.base_pos p.flip.base_mem p.flip.base_pos
    p.H p.U p.H_mem p.h_nn p.flip.H_mem p.u_nn
  refine ⟨P.tail k,H,U,hH,hU,th,tu,?_⟩
  intro i j
  have hw : Slice.weight (p.U i) (p.H j) = Gon.G i j := by
    rw [Slice.weight_apply,p.prod]
  rw [← hw]
  exact tends_weight (tu i) (th j)


end RankCompetition.NR01.Gale.Flag
