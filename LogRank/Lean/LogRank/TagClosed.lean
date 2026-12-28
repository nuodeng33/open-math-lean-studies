module

public import LogRank.TagClean

/-! A compact box for all minimum coefficients and probes. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.NilTest

open Finset
open scoped Classical
variable {Z : Type} {d k s j : ℕ}

open Jet Matrix Square Compression Filter Topology
variable {X J : Type} {t θ L R ε C : ℝ}

variable [Fintype Z] [Fintype J]
variable {p : Key Z d → ℝ} (M : Marks J p k θ)

abbrev Joint (Z : Type) (d : ℕ) := (Key Z d → ℝ) × Arrays Z d

def boxJoint (Z : Type) (d : ℕ) : Set (Joint Z d) :=
  {p : Key Z d → ℝ | ∀ i, p i ∈ Set.Icc (-1:ℝ) 1} ×ˢ boxes Z d

theorem compact_joint (Z : Type) (d : ℕ) : IsCompact (boxJoint Z d) :=
  (isCompact_pi_infinite fun _ => isCompact_Icc).prod (boxes_compact Z d)

theorem joint_mem {y : Key Z d → ℝ} (hy : en y ≤ 1) {H : Op Z d} (hH : Moment.Contractive H) :
    (y,fun a i => H a i) ∈ boxJoint Z d := by
  refine ⟨fun i => ?_,box_member hH⟩
  rw [en_sum] at hy
  exact abs_le.mp (abs_le_of_sq_le_sq (by
    rw [one_pow]
    exact le_trans (single_le_sum (f := fun j => y j ^ 2) (fun _ _ => sq_nonneg _)
      (mem_univ i)) hy) zero_le_one)

theorem positive_closed (z : X → Z → ℝ) (x : X) (d : ℕ) :
    IsClosed {v : Key Z d → ℝ | v ∈ positive z x} := by
  have h : {v : Key Z d → ℝ | v ∈ positive z x} =
      {v | Jet.F z x *ᵥ v = v} := by
    ext v
    change v ∈ positive z x ↔ _
    rw [mem_positive]
    exact ⟨fun hv => Jet.F_fix _ _ hv.1 hv.2,
      fun he => by rw [← he]; exact ⟨F_mem _ _ _,F_empty _ _ _⟩⟩
  rw [h]
  exact isClosed_eq (continuous_const.matrix_mulVec continuous_id) continuous_id

omit [Fintype Z] [Fintype J] in
theorem down_cont : Continuous (down (Z := Z) (J := J) (d := d)) :=
  continuous_pi fun a => continuous_apply (tagKey J a)

omit [Fintype Z] [Fintype J] in
theorem up_cont : Continuous (up (Z := Z) (d := d) J) := by
  refine continuous_pi fun a => ?_
  by_cases h : a ∈ Set.range (tagKey (Z := Z) (d := d) J)
  · obtain ⟨u,rfl⟩ := h
    simp only [up_key]
    exact continuous_apply _
  simp only [up,Rounds.place_out _ _ h]
  exact continuous_const

theorem clean_cont (L : ℝ) :
    Continuous (fun q : ℝ × (Key (Z ⊕ J) d → ℝ) => cleanMoment M L q.1 q.2) := by
  exact (down_cont.comp continuous_snd).sub (continuous_finsetSum _
    (fun j _ => (continuous_snd.dotProduct ((pick_cont M L j).comp continuous_fst)).smul
      continuous_const))

omit [Fintype Z] in
theorem sym_closed (Z : Type) (d : ℕ) : IsClosed {v : Key Z d → ℝ | central v} := by
  simp only [central,Set.ofPred_forall]
  exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ =>
    isClosed_eq (continuous_apply _) (continuous_apply _)

end LogRank.NilTest
