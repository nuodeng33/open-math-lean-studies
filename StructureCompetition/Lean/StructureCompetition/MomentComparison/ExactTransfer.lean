module

public import StructureCompetition.MomentComparison.ExactData

/-! The exact case needs only closure of unbounded-cost sums on the full unit sphere. -/
@[expose] public section
namespace StructureCompetition.MomentComparison
open Filter Topology Metric RealProjection
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

variable {U : Type*} [AddCommGroup U] [Module ℝ U]

variable {B : Set (Sym E →ₗ[ℝ] Sym F)} {Φ : Sym E →ₗ[ℝ] Sym F}
variable {K : Cone E} {L : Cone F}

lemma exact_generation (h : ∀ p : F, ‖p‖ = 1 → atom p ∈ closure (⋃ C, within B C)) :
    Generates (exactFamily B) (sphere 0 1) := by
  intro p hp ε he
  have ho : IsOpen {Y | nuclear (atom p - Y) < ε} :=
    isOpen_lt (nuclear_continuous.comp (continuous_const.sub continuous_id)) continuous_const
  have hh := h p ((dist_zero_right _).symm.trans (mem_sphere.mp hp))
  obtain ⟨Y,hy,hY⟩ := _root_.mem_closure_iff.mp hh _ ho (by
    change nuclear (atom p - atom p) < ε
    rw [sub_self,nuclear_eq_zero.mpr rfl]
    exact he)
  obtain ⟨C,hC⟩ := Set.mem_iUnion.mp hY
  obtain ⟨d,hd,hz⟩ := within_data hC
  exact ⟨C,(Y,0,d),hz,by change nuclear (atom p-Y)+0 < ε; rwa [add_zero],hd⟩

theorem semi_sphere : Semi (fun p : F => p ∈ sphere 0 1) :=
  (semi_unit PMap.id).congr (by simp only [mem_sphere,dist_zero_right,implies_true])

theorem semialgebraic_exact (hb : Semi (fun z => z ∈ B))
    (h : ∀ p : F, ‖p‖ = 1 → atom p ∈ closure (⋃ C, within B C)) :
    ∃ (C : ℝ) (a : ℕ), 1 ≤ C ∧
      ∀ (K : Cone E) (L : Cone F), Admissible K L B →
      (∀ ε : ℝ, 0 < ε → ε ≤ 1 → L.error^2 ≤ ε + C * ε ^ (-(a:ℝ)) * K.ratio) ∧
      (K.error^2 ≤ 1/2 → L.error ≤
        Real.sqrt (1+C) * (2:ℝ)^(1/(2+2*(a:ℝ))) * K.error^(1/((a:ℝ)+1))) := by
  obtain ⟨C,a,hC,hall⟩ := semialgebraic_comparison (exactFamily_semi hb)
    (Set.Subset.rfl) semi_sphere (approximates_iff.mpr (exact_generation h))
  refine ⟨C,a,hC,?_⟩
  intro K L ha
  rcases subsingleton_or_nontrivial F with hs|hs
  · have he : sphere (0:F) 1 = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro x
      simp [Subsingleton.elim x 0]
    have h0 : L.error = 0 := by simp [Cone.error,he]
    rw [h0,zero_pow (by decide : 2 ≠ 0)]
    have hc := K.ratio_nonneg
    have hk := K.error_nonneg
    constructor
    · intro ε he' _
      positivity
    intro _
    positivity
  obtain ⟨p,hp,hw⟩ := L.worst
  exact hall K L (exactFamily_controlled ha) p (by rwa [mem_sphere,dist_zero_right]) hw

end

end StructureCompetition.MomentComparison
