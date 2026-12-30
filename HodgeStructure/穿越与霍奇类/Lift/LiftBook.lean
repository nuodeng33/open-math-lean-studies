import LiftPanel

namespace SharedLift
open Metric StructureCompetition
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι P : Type*}
variable {D : Family ι P E} [Finite ι] [Nonempty ι]
variable [FiniteDimensional ℝ E] [Nontrivial E]


def Round (D : Family ι P E) : Prop :=
  (∀ i, (D.ideal i).Nonempty) ∧ (∀ i, D.ideal i ⊆ sphere (0:E) 1) ∧
    (∀ p, D.obs p ∈ D.ideal (D.label p))

def angle (D : Family ι P E) (j : ℕ) :=
  W D.ideal (sphere (0:E) 1) j

theorem compactUnit : IsCompact (sphere (0:E) 1) ∧ (sphere (0:E) 1).Nonempty :=
  ⟨isCompact_sphere _ _, NormedSpace.sphere_nonempty.mpr (by norm_num)⟩

theorem selectMenu (D : Family ι P E) {j : ℕ} (hj : 1 ≤ j) :
    ∃ T : Finset ι, T.Nonempty ∧ T.card ≤ j ∧ ∀ x ∈ sphere (0:E) 1,
      ∃ i ∈ T, strategyErr D.ideal i x ≤ angle D j := by
  obtain ⟨hc,hn⟩ := compactUnit (E:=E)
  obtain ⟨T,ht,hq,hcov⟩ :=
    (W_le_iff_closed_nbhd_cover D.ideal hc hn hj (angle D j)).mp (le_refl _)
  exact ⟨T,ht,hq,by
    intro x hx
    obtain ⟨i,hi,hu⟩ := Set.mem_iUnion₂.mp (hcov hx)
    exact ⟨i,hi,hu⟩⟩

omit [Finite ι] [Nonempty ι] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem cap {i : ι} (hd : Round D) {x : E} (hx : x ∈ sphere (0:E) 1) {t u : ℝ}
    (ht : strategyErr D.ideal i x ≤ t) (hu : u < 1-t^2/2) :
    ∃ y ∈ D.ideal i, u < ⟪x,y⟫ := by
  unfold strategyErr closedAttainable at ht
  rw [infDist_closure] at ht
  have hh : t^2 < 2 - 2*u := by linarith
  have hp : 0 < 2-2*u := lt_of_le_of_lt (sq_nonneg t) hh
  have hs : t < Real.sqrt (2-2*u) := by
    nlinarith [Real.sq_sqrt hp.le,Real.sqrt_nonneg (2-2*u)]
  obtain ⟨y,hy,hxy⟩ := (infDist_lt_iff (hd.1 i)).mp (ht.trans_lt hs)
  have hq := pow_lt_pow_left₀ hxy dist_nonneg (show 2 ≠ 0 by decide)
  rw [chord _ _ hx (hd.2.1 i hy),Real.sq_sqrt hp.le] at hq
  exact ⟨y,hy,by linarith⟩

theorem universal (hd : Round D) {j : ℕ} (hj : 1 ≤ j) :
    ∃ T : Finset ι, T.Nonempty ∧ T.card ≤ j ∧
      ∀ A k, Batch D A k → ∀ r δ : ℝ, r+δ < 1-(angle D j)^2/2 →
      ∃ B, Extension D A B T ∧ Robust D A B k δ r := by
  obtain ⟨T,ht,hq,hp⟩ := selectMenu D hj
  refine ⟨T,ht,hq,?_⟩
  intro A k h r δ hr
  obtain ⟨u,hru,hu⟩ := exists_between hr
  apply realize h hru
  intro x hx
  obtain ⟨i,hi,he⟩ := hp x hx
  obtain ⟨y,hy,hxy⟩ := cap hd hx he hu
  exact ⟨y,Set.mem_iUnion₂.mpr ⟨i,hi,hy⟩,hxy⟩

end
end SharedLift
