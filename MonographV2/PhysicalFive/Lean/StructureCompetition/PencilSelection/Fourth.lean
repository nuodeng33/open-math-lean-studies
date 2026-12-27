module

public import StructureCompetition.PencilSelection.Middle

/-!
# The full seventeen-dimensional square survives the limit

ONE-DIRECTION-SHARED.md §1 for THREE-SHARED.md §2.
The single apparent collision occurs between TQ and H².
The corrected column TQ + TX² - H² has leading degree eleven.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology ThreeShared
open scoped Polynomial
noncomputable section

def Data.partial (D : Data) : Table :=
  (((D.middle.push (D.t*X)).push (D.t*X^2)).push (D.t*D.h)).push (D.t*D.t)

def Data.full (D : Data) : Table := D.partial.push (D.t*D.q)

abbrev partialDegrees := [24,20,14,13,16,10,9,6,5,3,12,8,4,2,1,0]
abbrev fullDegrees := 11::partialDegrees

variable {B : ℕ → Data} {D : Data} {V4 : ℕ → Reg} {f : ℝ[X]}

theorem Near.partialFit (hb : Near B) :
    Fitted (fun n => (B n).partial) origin.partial partialDegrees := by
  have ht := monic_T P
  have h₁ : (T*X).natDegree = 13 := by rw [natDegree_mul_X,degree_T]; exact ht.ne_zero
  have h₂ : (T*X^2).natDegree = 14 := by rw [natDegree_mul_X_pow,degree_T]; exact ht.ne_zero
  have h₃ : (T*H).natDegree = 20 := by rw [ht.natDegree_mul (monic_H P),degree_T,degree_H]
  have h₄ : (T*T).natDegree = 24 := by rw [ht.natDegree_mul ht,degree_T]
  have hi := hb.middleFit.step (hb.fourth.mul (limit_const X)) h₁ (by decide) (by decide)
  have hj := hi.step (hb.fourth.mul (limit_const (X^2))) h₂ (by decide) (by decide)
  have hk := hj.step (hb.fourth.mul hb.octic) h₃ (by decide) (by decide)
  exact hk.step (hb.fourth.mul hb.fourth) h₄ (by decide) (by decide)

theorem corrected_column : T*origin.q + (T*X^2-H*H) = -(H*X^3) := by
  have he : T = H*X^4 := by rw [← L_eq]; rfl
  rw [origin_q,he,H_eq]
  ring

theorem Near.fullFit (hb : Near B) :
    Fitted (fun n => (B n).full) origin.full fullDegrees := by
  have hs := hb.partialFit.track.pivots
  have h₂ : T*X^2 ∈ origin.partial.space :=
    origin.partial.col_mem (by simp [Data.partial,Table.push,origin])
  have h₃ : H*H ∈ origin.partial.space :=
    origin.partial.col_mem (by simp [Data.partial,Data.middle,Table.push,origin])
  let z : ℝ[X] := -(H*X^3)
  have hz : z.natDegree = 11 := by
    rw [show z = -(H*X^3) from rfl,natDegree_neg,natDegree_mul_X_pow,degree_H]
    exact (monic_H P).ne_zero
  have hn : z ∉ origin.partial.space :=
    hs.outside (by intro h; rw [h,natDegree_zero] at hz; contradiction) (by rw [hz]; decide)
  have hc : z - T*origin.q ∈ origin.partial.space := by
    rw [show z = T*origin.q + (T*X^2-H*H) from corrected_column.symm,add_sub_cancel_left]
    exact origin.partial.space.sub_mem h₂ h₃
  refine hb.partialFit.push (hb.fourth.mul hb.quartic) ?_ ?_
  · intro h
    change T*origin.q ∈ origin.partial.space at h
    apply hn
    simpa only [sub_add_cancel] using origin.partial.space.add_mem hc h
  · change Pivots (augment origin.partial.space (T*origin.q)) _
    rw [← augment_eq hc]
    exact hs.extend hz (by decide)

theorem Valid.full_le (h : Valid D) : D.full.space ≤ D.v*D.v := by
  have hm := h.middle_le.trans (square_mono (u_v D))
  have h₁ := mul_mem_mul (D_T D) (e_v D (D_X D))
  have h₂ := mul_mem_mul (D_T D) (e_v D (D_S D))
  have h₃ := mul_mem_mul (D_T D) (u_v D (D_H D))
  have h₄ := mul_mem_mul (D_T D) (D_T D)
  have h₅ := mul_mem_mul (D_T D) (e_v D (D_Q D))
  exact augment_le (augment_le (augment_le (augment_le (augment_le hm h₁) h₂) h₃) h₄) h₅

theorem Near.full_eq (hb : Near B) :
    ∀ᶠ n in atTop, (B n).full.space = (B n).v*(B n).v :=
  hb.fullFit.track.eq (hb.valid.mono fun _ h => h.v_size)
    (hb.valid.mono fun _ h => h.full_le)

theorem Near.square_track (hb : Near B) :
    Tracked (fun n => (B n).v*(B n).v) (V*V) fullDegrees := by
  refine hb.fullFit.track.congr hb.full_eq ?_
  exact (hb.fullFit.track.size.eq origin_valid.v_size origin_valid.full_le).trans
    (by rw [origin_v])

theorem fourth_square_limit (hn : NormalPrefix P V4)
    (hf : Approaches (fun n => V4 n * V4 n) f) : f ∈ V * V := by
  obtain ⟨B,hb,he⟩ := normal_data hn
  have hs : Stable (fun n => V4 n*V4 n) (V*V) := by
    refine hb.square_track.stable.congr ?_
    filter_upwards [he] with n h
    rw [h]
  exact hs.closed hf

end
end StructureCompetition.PencilSelection
