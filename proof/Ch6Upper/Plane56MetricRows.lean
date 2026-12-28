module
public import Ch6Upper.Plane56Thin
public import Hist56.RegisterPrefix
public import Hist56.GateTail
public import Hist56.PhysicalChain

@[expose] public section

/-! Compare the reduced Euclidean metric with componentwise errors in the
actual polynomial. Both the cubic and the varying quartic are retained. -/
namespace Ch6Upper.Plane56.MeasureRows
open Set Polynomial Metric MF25.ChapterSix.HistoryJets MF25.ChapterSix.Quartic
open MultiplicationBudget.DropUnion StructureCompetition.PencilSelection
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

theorem norm_of_bounds {n : ℕ} (hn : n ≤ 64) (v : AvoidEucl n) {e : ℝ}
    (he : 0 ≤ e) (hv : ∀ i, |v i| ≤ e) : ‖v‖ ≤ 8 * e := by
  rw [PiLp.norm_eq_of_L2,Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ ∑ _ : Fin n, e^2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hv i) _
    _ = (n:ℝ)*e^2 := by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    _ ≤ 64*e^2 := mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (sq_nonneg _)
    _ = _ := by ring

theorem dist_of_bounds {n : ℕ} (hn : n ≤ 64) (x y : AvoidEucl n) {e : ℝ}
    (he : 0 ≤ e) (hv : ∀ i, |x i-y i| ≤ e) : dist x y ≤ 8 * e := by
  rw [dist_eq_norm]
  exact norm_of_bounds hn _ he hv

theorem proj_bound {p q : ℝ[X]} {e : ℝ} (he : 0 ≤ e)
    (hl : ∀ j : ℕ, 3 ≤ j → j ≤ 54 → |p.coeff j - q.coeff j| ≤ e) :
    dist (project p) (project q) ≤ 9 * e := by
  have h : dist (projectBase p) (projectBase q) ≤ 8 * e := by
    apply dist_of_bounds (by decide) _ _ he
    intro i
    change |(if i.val = 50 then p.coeff 3 else p.coeff (i.val+5)) -
      (if i.val = 50 then q.coeff 3 else q.coeff (i.val+5))| ≤ e
    split_ifs <;> exact hl _ (by omega) (by omega)
  have j : dist (p.coeff 4) (q.coeff 4) ≤ e := by
    rw [Real.dist_eq]
    exact hl _ (by decide) (by decide)
  rw [WithLp.prod_dist_eq_of_L2,Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  change (dist (projectBase p) (projectBase q))^2 + (dist (p.coeff 4) (q.coeff 4))^2 ≤ _
  exact (add_le_add (pow_le_pow_left₀ dist_nonneg h 2)
    (pow_le_pow_left₀ dist_nonneg j 2)).trans (by nlinarith [sq_nonneg e])

theorem row_of_projection (p q : ℝ[X]) (j : ℕ) (hj : 3 ≤ j) (hi : j ≤ 54) :
    |p.coeff j - q.coeff j| ≤ dist (project p) (project q) := by
  have h (i : Fin 51) :
      |projectBase p i - projectBase q i| ≤ dist (project p) (project q) := by
    rw [←Real.dist_eq]
    exact (PiLp.dist_apply_le (projectBase p) (projectBase q) i).trans
      (WithLp.dist_fst_le (project p) (project q))
  rcases (by omega : j = 3 ∨ j = 4 ∨ 5 ≤ j) with rfl|rfl|hj'
  · exact h 50
  · rw [←Real.dist_eq]
    exact WithLp.dist_snd_le (project p) (project q)
  · let i : Fin 51 := ⟨j-5,by omega⟩
    have hi' : i.val ≠ 50 := by dsimp [i]; omega
    have hsub : i.val+5=j := by dsimp [i]; omega
    have hg (f : ℝ[X]) : projectBase f i = f.coeff j := by
      change (if i.val = 50 then f.coeff 3 else f.coeff (i.val+5)) = f.coeff j
      rw [ite_eq_right hi',hsub]
    simpa only [hg] using h i

theorem row_of_normalized {p q : ℝ[X]} (hp : normalized p) (hq : normalized q)
    (i : Fin 57) (hi : 3 ≤ i.val) :
    |p.coeff i.val - q.coeff i.val| ≤ dist (project p) (project q) := by
  by_cases low : i.val ≤ 54
  · exact row_of_projection p q _ hi low
  have e : p.coeff i.val = q.coeff i.val := by
    rcases (by omega : i.val = 55 ∨ i.val = 56) with a|a
    · rw [a,hp.2,hq.2]
    · rw [a,hp.1,hq.1]
  rw [e,sub_self,abs_zero]
  exact dist_nonneg

theorem lift_raw {y : Full} (hy : y ∈ rawHorizontal ∪ rawTilted) :
    ∃ q : ℝ[X], normalized q ∧ q.natDegree = 56 ∧ project q = y ∧
      ∃ V, Program initial 8 V ∧ q ∈ V := by
  rcases hy with ⟨l,v,hv,he⟩ | ⟨l,v,hv,he⟩
  · exact ⟨_,hv,horizontal_exact_degree l v hv,he,horizontal_eight_gate_program _ _⟩
  · exact ⟨_,hv,tilted_exact_degree l v hv,he,tilted_eight_gate_program _ _⟩

#print axioms dist_of_bounds
#print axioms proj_bound
#print axioms row_of_normalized
#print axioms lift_raw
end
end Ch6Upper.Plane56.MeasureRows
