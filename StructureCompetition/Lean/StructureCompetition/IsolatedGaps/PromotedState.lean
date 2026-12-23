module

public import StructureCompetition.IsolatedGaps.PromotionMap

/-! An actual one-gate state on the open source chart and its only auxiliary coordinate. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module
open scoped Polynomial
noncomputable section

variable {l m : Level} {σ : Side} {c : ℝ} {x : Space l} {P : Prefix} {v : Twelve}

lemma extraRead_degree (l : Level) (P : Prefix) (v : Twelve) :
    (extraRead l P v).natDegree ≤ cap l := by
  apply below_iff.mp
  apply combination_mem
  intro i
  by_cases h : l ≠ .six ∨ i.val ≠ 11
  · exact below_subset (old_bounded P l) (column_w_mem P i h)
  push Not at h
  rw [h.1,wColumn,h.2]
  norm_num [cap,below_iff]

lemma extraRead_mem (h : l = .six → v 11 = 0) : extraRead l P v ∈ old P l := by
  unfold extraRead combination
  apply Submodule.sum_mem
  intro i _
  by_cases hi : l ≠ .six ∨ i.val ≠ 11
  · exact (old P l).smul_mem _ (column_w_mem P _ hi)
  push Not at hi
  have ht : i = 11 := Fin.ext hi.2
  rw [ht,h hi.1,zero_smul]
  exact (old P l).zero_mem

theorem source_state (h : Hit l σ c (encode l 1 x)) :
    Basic l c (augment (old (chosenP l σ x) l) (encode l 1 x)) := by
  obtain ⟨b,hb,s,hm⟩ := h
  have hy := encode_head l 1 x
  have hq := head_add l (fold l σ c b s) 1 hb.1
  have hw := hm
  unfold family at hw
  obtain ⟨hz,_,hg⟩ := hy.read hq hw
  have hall : Basic l c (family l σ c b s) := .inr ⟨σ,b,s,hb,rfl⟩
  have he : family l σ c b s = augment (old (chosenP l σ x) l) (encode l 1 x) := by
    rw [chosenP,hz,hg]
    exact (augment_eq ((monic_member hy.top hq.top).mp hm)).symm
  rwa [← he]

theorem promoted_state (l : Level) (σ : Side) (x : Space l) (v : Twelve)
    (h : l = .six → v 11 = 0) :
    let P := chosenP l σ x
    let W := augment (old P l) (encode l 1 x)
    Program W 1 (augment W (promoted l σ (x,v))) := by
  let Q := chosenP l σ x
  have he : Form Q (old Q l) (encode l 1 x) (promoted l σ (x,v)) :=
    ⟨0,(old Q l).zero_mem,_,factor_mem Q v,_,extraRead_mem h,by
      rw [add_zero,add_sub_cancel];rfl⟩
  exact he.realize (old_V ..)

theorem exact_promotion (h : Hit l σ c (encode l 1 x)) (hm : m.height = l.height+3)
    (hv : l = .six → v 11 = 0) :
    InImage m c (promoted l σ (x,v)) :=
  ⟨_,.step hm (source_state h) (promoted_state l σ x v hv),new_mem _ _⟩

end

end StructureCompetition.IsolatedGaps
