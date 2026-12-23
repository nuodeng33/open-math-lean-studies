module

public import StructureCompetition.IsolatedGaps.Twice

/-! Normalized exact coverage is unchanged by any genuine one- or two-stage promotion at the stated degrees. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module
open scoped Polynomial
noncomputable section

inductive Reach (c : ℝ) : Level → Reg → Prop where
  | basic {l : Level} {W : Reg} (hw : Basic l c W) : Reach c l W
  | step {l m : Level} {W S : Reg} (hm : m.height = l.height+3)
      (hw : Basic l c W) (hs : Program W 1 S) : Reach c m S
  | twice {W S R : Reg} {M : ℝ[X]} (hw : Basic .six c W) (hs : Program W 1 S)
      (hm : M ∈ S) (hd : M.natDegree = 44) (hr : Program S 1 R) : Reach c .eight R

def InImage (l : Level) (c : ℝ) (Y : ℝ[X]) := ∃ W, Reach c l W ∧ Y ∈ W

variable {l : Level} {W : Reg} {Y : ℝ[X]} {z g c : ℝ}

lemma Basic.readout (hw : Basic l c W) (hy : Y ∈ W) (hd : Y.natDegree = l.degree)
    (ht : Y.coeff l.degree = 1) : Covered l c Y := by
  have same {P : Prefix} {Q : ℝ[X]} {z β g : ℝ} (hq : Head l Q z β g)
      (hm : Y ∈ augment (old P l) Q) : Head l Y z β g := by
    have hh := cap_gap l
    have he := (monic_member ht hq.top).mp hm
    have hc := (above_eq he (by omega : cap l < l.degree-1)).trans hq.center
    have hb : MonicBlock l.height Y := by
      refine ⟨aligned_iff.mpr ⟨hd.le,?_⟩,ht⟩
      rw [mul_zero,zero_mul]
      exact hc
    exact ⟨hb,(above_eq he (by omega)).trans hq.2.1,(above_eq he (by omega)).trans hq.2.2.1,
      (above_eq he (by omega)).trans hq.2.2.2⟩
  rcases hw with ⟨Q,z,g,hq,rfl⟩|⟨σ,b,s,hb,rfl⟩
  · exact Or.inl ⟨z,g,same hq hy⟩
  have hq := head_add l (fold l σ c b s) 1 hb.1
  have hp := same (P := normal l (fold l σ c b s) (b.coeff (l.degree-5)) σ.code) hq hy
  have hs : Hit l σ c Y := ⟨b,hb,s,hy⟩
  exact Or.inr ⟨_,_,hp,by cases σ <;> simp [hs]⟩

theorem extended_iff (hd : Y.natDegree = l.degree) (ht : Y.coeff l.degree = 1) (c : ℝ) :
    InImage l c Y ↔ Covered l c Y := by
  constructor
  · rintro ⟨W,hw,hy⟩
    cases hw with
    | basic h => exact h.readout hy hd ht
    | step h hw hs => exact one_gate_covered h hw hs hy hd ht c
    | twice hw hs hm hm' hr => exact two_gates_covered hw hs hm hm' hr hy hd ht c
  intro h
  obtain ⟨W,hw,hy⟩ := h.space
  exact ⟨W,.basic hw,hy⟩

theorem image_test (hy : Head l Y z 1 g) (c : ℝ) :
    ¬InImage l c Y ↔ Miss l c Y := by
  rw [extended_iff hy.degree hy.top,Covered,Miss]
  constructor
  · intro h
    exact ⟨fun he => h (.inr ⟨z,g,hy,.inl he⟩),fun he => h (.inr ⟨z,g,hy,.inr he⟩)⟩
  rintro ⟨hp,hn⟩ (⟨_,_,h⟩|⟨_,_,_,ha|ha⟩)
  · exact one_ne_zero (hy.2.2.1.symm.trans h.2.2.1)
  · exact hp ha
  exact hn ha

theorem prescribed_gap (l : Level) (c : ℝ) :
    (∃ Y z g, Head l Y z 1 g ∧ ¬InImage l c Y) ↔ |displacement l c| < 1/2 := by
  rw [← joint_gap]
  exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun hy => image_test hy c

end

end StructureCompetition.IsolatedGaps
