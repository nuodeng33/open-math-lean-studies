module

public import StructureCompetition.Intrinsic.InnerRadii

/-! Uniform local lifting by induction on the number of active constraints. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

namespace Lift
open RealProjection SemiGeometry Metric Module
open scoped Classical
variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {ι : Type} {c : HeightRule E ι} {f : E → Y} {L : Set Y}

variable [Fintype ι] [FiniteDimensional ℝ Y] {k m : ℕ}

lemma Data.fixed_indices (D : Data c f L) (J : Finset ι)
    (hJ : J.card ≤ m+1) (old : Valid c f L k m) :
    ∃ K : ℕ, 0 < K ∧ ∀ x ∈ c.domain, active c x = J → pointLift c f L K x := by
  obtain ⟨B,_,hg⟩ := D.radii_gap J (finrank ℝ Y) le_rfl
  obtain ⟨K,hK,work⟩ := D.shell_step J B hJ old
  refine ⟨K,hK,fun x hx he U hu => ?_⟩
  obtain ⟨ρ,hρ,hf,inside⟩ := small_far c x hu
  rw [he] at hf
  obtain ⟨r,hr,inc⟩ := radii (finrank ℝ Y) hρ
  refine D.fills hx he hK hf inside r hr (hg x r) (fun i => ?_)
  filter_upwards [work x hx he _ _ (hr i.castSucc).1 (inc i)
    (hf.mono (hr i.succ).2)] with t ht
  exact ht.trans (image_mono (inter_subset_inter_left _
    (fun v hv => inside v (le_trans (le_of_lt hv) (hr i.succ).2))))

omit [FiniteDimensional ℝ Y] [FiniteDimensional ℝ E] in
lemma Data.base (D : Data c f L) : Valid c f L 1 0 := by
  intro x hx hn U hu
  apply mem_of_superset (D.push x hx U hu)
  apply image_mono
  rintro v ⟨hv,hd⟩
  refine ⟨hv,hd,fun i hi => ?_⟩
  exact False.elim ((Nat.not_lt.mpr hn) (Finset.card_pos.mpr ⟨i,active_mem.mpr hi⟩))

theorem Data.uniform (D : Data c f L) (m : ℕ) : ∃ k : ℕ, 0 < k ∧ Valid c f L k m := by
  induction m with
  | zero => exact ⟨1,one_pos,D.base⟩
  | succ m ih =>
    obtain ⟨k,_,old⟩ := ih
    have each (J : Finset ι) : ∃ K : ℕ, J.card ≤ m+1 →
        ∀ x ∈ c.domain, active c x = J → pointLift c f L K x := by
      by_cases hc : J.card ≤ m+1
      · obtain ⟨K,_,hK⟩ := D.fixed_indices J hc old
        exact ⟨K,fun _ => hK⟩
      exact ⟨1,fun h => False.elim (hc h)⟩
    choose K hk using each
    refine ⟨Finset.univ.sup K + 1,Nat.succ_pos _,fun x hx hn => ?_⟩
    exact (hk _ hn x hx rfl).mono
      ((Finset.le_sup (f := K) (Finset.mem_univ _)).trans (Nat.le_succ _))

theorem Data.lifts (D : Data c f L) : ∃ k : ℕ, 0 < k ∧ c.Lifts k f L := by
  obtain ⟨k,hk,h⟩ := D.uniform (Fintype.card ι)
  exact ⟨k,hk,fun x hx => h x hx (Finset.card_le_univ _)⟩

end Lift

end
end StructureCompetition.Intrinsic
