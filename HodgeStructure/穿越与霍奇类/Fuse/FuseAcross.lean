import FusePotential

namespace ExactEdges
open JointSlope Finset
noncomputable section

variable {I : Type*} [Fintype I] {E : I → I → Prop} {w s t d : I → ℝ}
variable [Nonempty I] {q : ℝ}

omit [Nonempty I] in
theorem find_crossing (hw : ∀ i, 0 < w i) (hm : stable E (fun i => w i*s i))
    (ht : 0 < ∑ i, w i*(s i*t i)) : ∃ i j, across E s i j := by
  classical
  have hi : ∃ i, 0 < s i := by
    by_contra! hn
    have hh := (Finset.sum_eq_zero_iff_of_nonpos (fun i _ =>
      mul_nonpos_of_nonneg_of_nonpos (hw i).le (hn i))).mp hm.1
    have hz (i : I) : s i = 0 := (mul_eq_zero.mp (hh i (mem_univ i))).resolve_left (hw i).ne'
    simp [hz] at ht
  obtain ⟨i,hi⟩ := hi
  let R := Finset.univ.filter (fun j => Relation.ReflTransGen E i j)
  have hk (j : I) : j ∈ R ↔ Relation.ReflTransGen E i j := by simp [R]
  have hp := (hk i).mpr Relation.ReflTransGen.refl
  have hU : Upper E R := fun j k h hj => (hk _).mpr (((hk _).mp hj).tail h)
  have hl : (∑ j ∈ R, w j*s j) ≤ 0 := by
    by_cases hs : R = Finset.univ
    · rw [hs]; exact hm.1.le
    exact (hm.2 R hU ⟨i,hp⟩ hs).le
  have he : ∃ j ∈ R, s j < 0 := by
    by_contra! h
    exact hl.not_gt (Finset.sum_pos' (fun j hj => mul_nonneg (hw j).le (h j hj))
      ⟨i,hp,mul_pos (hw i) hi⟩)
  obtain ⟨j,hj,h⟩ := he
  exact ⟨i,j,hi,h,(hk j).mp hj⟩

theorem no_better (hw : ∀ i, 0 < w i) (h1 : ∑ i, w i = 1)
    (hm : stable E (fun i => w i*s i)) (hq : 0 < q)
    (ht : q ≤ ∑ i, w i*(s i*t i)) :
    ∃ i j, across E s i j ∧ 4*q ≤ (s i-s j)*(t i-t j) := by
  by_cases hp : constrained E s t q
  · obtain ⟨i,j,h⟩ := find_crossing hw hm (hq.trans_le ht)
    exact ⟨i,j,h,(path_equal hw h1 hm hq.le hp ht h).1.ge⟩
  unfold constrained at hp
  push Not at hp
  obtain ⟨i,j,he,hh⟩ := hp
  exact ⟨i,j,he,hh.le⟩

end
end ExactEdges
