module

public import StructureCompetition.SharedReadout.Grass

/-!
# Replacing a prescribed family by its compact closure

Both widths are unchanged by closure. Each positive finite budget
has an optimal list in the closure, and every tolerance admits an
actual approximating list in the original family.
See SHARED-READOUT.md lines 19–22.
-/

@[expose] public section
namespace StructureCompetition.SharedReadout
open Set
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {A : Set (Space E)} {k : ℕ}

lemma worst_stable (W : Space E) (hk : 0 < k) (T U : Fin k → Space E)
    {ε : ℝ} (he : 0 ≤ ε)
    (hd : ∀ i, dist (T i).starProjection (U i).starProjection ≤ ε) :
    worst W T ≤ worst W U + ε := by
  refine worst_le (add_nonneg (worst_nonneg _ _) he) ?_
  intro z hz
  obtain ⟨i,hi⟩ := chooseLoss_attained hk U (z:E)
  refine ⟨i,?_⟩
  have h := (abs_le.mp (gap_loss (T i) (U i) z)).2
  rw [show ‖(z:E)‖ = 1 from hz,mul_one,hi] at h
  linarith [hd i,chooseLoss_le_worst hk U z hz]

lemma approximate_list (W : Space E) (hk : 0 < k) (T : Fin k → grass A)
    {ε : ℝ} (he : 0 < ε) :
    ∃ U : Fin k → A, worst W (fun i => (U i).val) ≤ worst W (fun i => (T i).val) + ε := by
  choose U hU _ hd using fun i => (grass_iff_same_rank.mp (T i).property) ε he
  refine ⟨fun i => ⟨U i,hU i⟩,worst_stable W hk _ _ he.le ?_⟩
  intro i
  rw [dist_comm]
  exact (hd i).le

theorem width_grass (W : Space E) (hA : A.Nonempty) (hk : 0 < k) :
    width W (grass A) k = width W A k := by
  let : Nonempty (grass A) := (hA.mono (subset_grass A)).to_subtype
  refine le_antisymm (width_antitone_family W k hA (subset_grass A)) (le_ciInf ?_)
  intro T
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨U,hU⟩ := approximate_list W hk T he
  exact (width_le_worst W U).trans hU

theorem adaptive_grass (W : Space E) (hA : A.Nonempty) :
    adaptive W (grass A) = adaptive W A := by
  let : Nonempty A := hA.to_subtype
  let : Nonempty (grass A) := (hA.mono (subset_grass A)).to_subtype
  unfold adaptive
  apply iSup_congr
  intro z
  refine le_antisymm (le_ciInf ?_) (le_ciInf ?_)
  · intro S
    exact ciInf_le ⟨0,by rintro _ ⟨_,rfl⟩; exact loss_nonneg _ _⟩
      (⟨S.val,subset_grass A S.property⟩ : grass A)
  · intro T
    apply le_of_forall_pos_le_add
    intro ε he
    obtain ⟨S,hS,_,hd⟩ := (grass_iff_same_rank.mp T.property) ε he
    refine ciInf_le_of_le ⟨0,by rintro _ ⟨_,rfl⟩; exact loss_nonneg _ _⟩
      (⟨S,hS⟩ : A) ?_
    have h := (abs_le.mp (gap_loss T.val S z.val)).1
    rw [show ‖z.val.val‖ = 1 from z.property,mul_one] at h
    change loss S z.val ≤ _
    linarith

def projectorWorst (W : Space E) (P : Fin k → projectors A) : ℝ :=
  worst W (fun i => (P i).val.range)

theorem projectorWorst_lipschitz (W : Space E) (hk : 0 < k) :
    LipschitzWith 1 (projectorWorst W : (Fin k → projectors A) → ℝ) := by
  have bound (P Q : Fin k → projectors A) :
      projectorWorst W P ≤ projectorWorst W Q + dist P Q := by
    apply worst_stable W hk _ _ dist_nonneg
    intro i
    rw [← projector_range (P i).property,← projector_range (Q i).property]
    exact dist_le_pi_dist P Q i
  apply LipschitzWith.of_dist_le_mul
  intro P Q
  rw [Real.dist_eq,NNReal.coe_one,one_mul,abs_le]
  have h := bound Q P
  rw [dist_comm] at h
  constructor <;> linarith [bound P Q]

theorem optimal_list (W : Space E) (hA : A.Nonempty) (hk : 0 < k) :
    ∃ T : Fin k → grass A, worst W (fun i => (T i).val) = width W A k := by
  obtain ⟨S,hS⟩ := hA
  let : Nonempty (projectors A) := ⟨⟨S.starProjection,subset_grass A hS⟩⟩
  let : CompactSpace (projectors A) := isCompact_iff_compactSpace.mp (projectors_compact A)
  obtain ⟨P,_,hm⟩ := isCompact_univ.exists_isMinOn
    (s := (univ : Set (Fin k → projectors A))) univ_nonempty
    (projectorWorst_lipschitz W hk).continuous.continuousOn
  let T := fun i : Fin k => (⟨(P i).val.range,range_in_grass (P i).property⟩ : grass A)
  refine ⟨T,le_antisymm ?_ ?_⟩
  · let : Nonempty A := ⟨⟨S,hS⟩⟩
    apply le_ciInf
    intro U
    let Q := fun i : Fin k => (⟨(U i).val.starProjection,
      subset_grass A (U i).property⟩ : projectors A)
    have hq : projectorWorst W Q = worst W (fun i => (U i).val) := by
      simp only [projectorWorst,Q,Submodule.range_starProjection]
    rw [← hq]
    exact hm (mem_univ Q)
  · rw [← width_grass W ⟨S,hS⟩ hk]
    exact width_le_worst W T

theorem near_optimal_list (W : Space E) (hA : A.Nonempty) (hk : 0 < k)
    {ε : ℝ} (he : 0 < ε) :
    ∃ T : Fin k → A, worst W (fun i => (T i).val) ≤ width W A k + ε := by
  obtain ⟨T,h⟩ := optimal_list W hA hk
  rw [← h]
  exact approximate_list W hk T he

theorem width_zero_iff (W : Space E) (hA : A.Nonempty) (hk : 0 < k) :
    width W A k = 0 ↔ ∃ S ∈ grass A, W ≤ S := by
  constructor
  · intro hz
    have hz₁ : width W A 1 = 0 := by
      symm
      apply (width_nonneg W A 1).eq_or_lt.resolve_right
      intro hp
      exact (width_pos hA hk hp).ne' hz
    obtain ⟨T,hT⟩ := optimal_list W hA (show 0 < 1 by decide)
    have h : (fun i => (T i).val) = (fun _ : Fin 1 => (T 0).val) :=
      funext fun i => congrArg (fun j => (T j).val) (Subsingleton.elim _ _)
    rw [h,worst_one,hz₁] at hT
    refine ⟨_,(T 0).property,?_⟩
    intro x hx
    have hb := (residual W (T 0).val).le_opNorm (⟨x,hx⟩ : W)
    rw [hT,zero_mul] at hb
    have he := norm_le_zero_iff.mp hb
    change x - (T 0).val.starProjection x = 0 at he
    exact Submodule.starProjection_eq_self_iff.mp (sub_eq_zero.mp he).symm
  · rintro ⟨S,hS,h⟩
    rw [←width_grass W hA hk]
    refine le_antisymm ((width_le_worst W (fun _ : Fin k => (⟨S,hS⟩ : grass A))).trans
      (worst_le le_rfl ?_)) (width_nonneg _ _ _)
    intro x _
    exact ⟨⟨0,hk⟩,(loss_of_mem (h x.property)).le⟩

end
end StructureCompetition.SharedReadout
