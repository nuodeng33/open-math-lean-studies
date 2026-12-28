import Chapter10SelectLine

/-! Every candidate arm recovers a retained position and its unique mark. -/
namespace StructureCompetition.Physical45.CompensationRoots.Chosen
open Marks45 Set Filter Topology SevenActual BoxCheck.Four
open Radial (arm degreeAt Incidence)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 11000
set_option maxHeartbeats 2500000


variable (u : Config) {y v : ℝ} {d : Thirteen}

theorem forced_x (hy : y ∈ Ioo lo hi) (h : Matches u y v d) :
    d 0 = -1-lineY y v := by
  change d 0 = mark u y v 0
  apply same_line (positive u).ne'
  · exact (h 4 (by decide)).trans (by
      have e := lower_equation u hy 4 (by decide) (by decide) v
      simpa [rowMark,correction] using e.symm)
  · exact (h 15 (by decide)).trans (by
      have e := lower_equation u hy 15 (by decide) (by decide) v
      simpa [rowMark,correction] using e.symm)
  · exact (h 27 (by decide)).trans (by
      have e := lower_equation u hy 27 (by decide) (by decide) v
      simpa [rowMark,correction] using e.symm)
  · exact (h 38 (by decide)).trans (upper_equation u hy 1 v).symm

def candidate (y v z : ℝ) := armCore u.k u.n v (lineY y v) z

theorem before_q (z : ℝ) (hy : y ∈ Ioo lo hi) (i : ℕ)
    (hi : i < 36) (hd : degreeAt i ≤ 24) (v : ℝ) :
    arm (frame u) (candidate u y v z) v i = fittedRow u y i v +
      correction (u.k) (u.n) i (reciprocalRows v (lineY y v) z) := by
  have h := guard_line hy v
  unfold fittedRow frame candidate
  rw [sextic,quintic,ite_eq_left hi,ite_eq_left hi]
  unfold degreeAt at hd
  have he : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 := by omega
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact unpack_0 _ _ _ _ _ _
  · exact unpack_1 _ _ _ _ _ _
  · exact unpack_2 _ _ _ _ _ _
  · exact unpack_3 _ _ _ _ _ _
  · exact unpack_4 _ _ _ _ _ _
  · exact unpack_5 _ _ _ _ _ _
  · exact unpack_6 _ _ _ _ _ _
  · exact unpack_12 _ _ _ _ _ _
  · exact unpack_13 _ _ _ _ _ _ h
  · exact unpack_14 _ _ _ _ _ _ h
  · exact unpack_15 _ _ _ _ _ _ h
  · exact unpack_16 _ _ _ _ _ _
  · exact unpack_17 _ _ _ _ _ _
  · exact unpack_24 _ _ _ _ _ _
  · exact unpack_25 _ _ _ _ _ _ h
  · exact unpack_26 _ _ _ _ _ _ h
  · exact unpack_27 _ _ _ _ _ _ h
  · exact unpack_28 _ _ _ _ _ _
  · exact unpack_29 _ _ _ _ _ _


theorem forced_entries (hy : y ∈ Ioo lo hi) (h : Matches u y v d) :
    d = candidate u y v (1-d 2) := by
  apply all_entries (w:=frame u) (v:=v)
  · intro i hi
    have hb : i ∈ tested := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      simp only [tested,List.mem_cons,List.not_mem_nil,or_false]
      omega
    have hd : i < 36 ∧ degreeAt i ≤ 24 ∧ i ≠ 13 ∧ i ≠ 25 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      unfold degreeAt
      omega
    rw [h i hb,before_q u _ hy i hd.1 hd.2.1]
    simp [correction,hd.2.2.1,hd.2.2.2]
  · exact forced_x u hy h
  · change d 2 = 1-(1-d 2)
    ring
  · exact guard_line hy v

private theorem lower_both {k n : ℝ} (hk : k ≠ 0) {R : ℝ × ℝ}
    (a : correction k n 13 R = 0) (b : correction k n 25 R = 0) :
    R = (0,0) := by
  have r : R.1-γ*R.2 = 0 := (mul_eq_zero.mp a).resolve_left (neg_ne_zero.mpr hk)
  change -n*(R.1-γ*R.2)-k^2*R.2 = 0 at b
  rw [r,mul_zero,zero_sub,neg_eq_zero] at b
  have h := (mul_eq_zero.mp b).resolve_left (pow_ne_zero 2 hk)
  rw [h,mul_zero,sub_zero] at r
  exact Prod.ext r h

theorem forced_rows (hy : y ∈ Ioo lo hi) (h : Matches u y v d) :
    reciprocalRows v (lineY y v) (1-d 2) = (0,0) := by
  have eq := forced_entries u hy h
  have a := h 13 (by decide)
  have b := h 25 (by decide)
  rw [eq,before_q u _ hy 13 (by decide) (by decide)] at a
  rw [eq,before_q u _ hy 25 (by decide) (by decide)] at b
  exact lower_both (k_ne u) (add_eq_left.mp a) (add_eq_left.mp b)

theorem forced_position (hy : y ∈ Ioo lo hi) (hp : Phi y = 0) (h : Matches u y v d) :
    Retained u y v ∧ d = mark u y v := by
  have r := forced_rows u hy h
  have hv : listed y v := by
    rcases (reciprocal_all hy hp _ _).mp r with h' | h'
    · exact Or.inl h'.1
    · exact Or.inr h'.2.1
  have hz : 1-d 2 = lineZ y v :=
    upperArm_unique (upperDen_guard hy hv) (congrArg Prod.snd r)
  have hd := forced_entries u hy h
  rw [hz] at hd
  refine ⟨⟨hv,?_⟩,hd⟩
  have a := h 36 (by decide)
  rw [hd] at a
  change rowMark u y 36 v = u.p.h + v*((u.p.h+u.p.s)-u.p.h) at a
  rw [upper_const u hy,add_sub_cancel_left] at a
  exact a

#print axioms forced_x
#print axioms forced_entries
#print axioms forced_position
end
end StructureCompetition.Physical45.CompensationRoots.Chosen
