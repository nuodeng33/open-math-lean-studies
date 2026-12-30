import FuseFamily

namespace ExactEdges
open JointSlope Finset
noncomputable section

variable {I : Type*} [Fintype I] {E : I → I → Prop} {w s t d : I → ℝ}
variable {q : ℝ} {v : I → ℝ}

def across (E : I → I → Prop) (s : I → ℝ) (i j : I) :=
  0 < s i ∧ s j < 0 ∧ Relation.ReflTransGen E i j

def constrained (E : I → I → Prop) (s t : I → ℝ) (q : ℝ) :=
  ∀ i j, across E s i j → (s i - s j)*(t i - t j) ≤ 4*q

theorem bound_lift [Nonempty I] (hu : ∀ i j, across E s i j → v i ≤ v j) :
    ∃ u : I → ℝ, rising E u ∧ ∀ i, s i * v i ≤ s i * u i := by
  classical
  obtain ⟨k,_,hk⟩ := Finset.exists_min_image Finset.univ v Finset.univ_nonempty
  let R (j : I) := insert k (univ.filter fun i => 0 < s i ∧ Relation.ReflTransGen E i j)
  have ht (j : I) : (R j).Nonempty := Finset.insert_nonempty _ _
  choose a ha hmax using fun j => Finset.exists_max_image (R j) v (ht j)
  refine ⟨fun j => v (a j),?_,?_⟩
  · intro i j he
    apply hmax j
    rcases Finset.mem_insert.mp (ha i) with h0 | h
    · exact Finset.mem_insert.mpr (Or.inl h0)
    obtain ⟨_,hp,hs⟩ := Finset.mem_filter.mp h
    exact Finset.mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,hp,hs.tail he⟩)
  intro i
  rcases lt_trichotomy (s i) 0 with h | h | h
  · apply mul_le_mul_of_nonpos_left _ h.le
    rcases Finset.mem_insert.mp (ha i) with he | he
    · change v (a i) ≤ v i
      rw [he]
      exact hk i (mem_univ _)
    obtain ⟨_,hp,hi⟩ := mem_filter.mp he
    exact hu _ _ ⟨hp,h,hi⟩
  · simp [h]
  · exact mul_le_mul_of_nonneg_left (hmax i i
      (Finset.mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,h,.refl⟩))) h.le

omit [Fintype I] in
theorem safe_path (hp : constrained E s t q) (hq : 0 ≤ q) :
    ∀ i j, across E s i j →
       potential s (fun k => s k * t k) q i ≤ potential s (fun k => s k * t k) q j := by
  intro i j h
  apply (polarity h.1 h.2.1 q).mp
  rw [productBond, div_le_iff₀ (sub_pos.mpr (h.2.1.trans h.1))]
  have h1 := mul_le_mul_of_nonneg_right (hp i j h) (mul_pos h.1 (neg_pos.mpr h.2.1)).le
  have h2 := mul_nonneg hq (sq_nonneg (s i+s j))
  apply le_of_mul_le_mul_left _ (sub_pos.mpr (h.2.1.trans h.1))
  linarith

end
end ExactEdges
