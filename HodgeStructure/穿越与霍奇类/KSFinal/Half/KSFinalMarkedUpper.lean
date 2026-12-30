import KSFinalMarkedLower

namespace KSFinal
noncomputable section
open Forms
variable {K N I : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Fintype N] [DecidableEq N]

namespace Family
variable (F : Family K I (Square K N))


variable [DecidableEq I] [Fintype I] [Invertible (2:K)]
    (C : (Square K N)ˣ) (hc : C.val.transpose = -C.val)
    (hf : ∀ i, (adjoint C hc).ρ (F.E i) = F.E i)
    (hd : Fintype.card I = 9) (hn : Fintype.card N = 32)
    (G : Energy K (Square K N)) (hg : F.Adapted (adjoint C hc) G)

include hf hd hn hg

theorem perpendicular_all (i : I) (x : Square K N) :
    G.B (F.E i) (x - F.proj (tr K N) x) = 0 := by
  have h : 0 < (Finset.univ.erase i).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,hd]
    decide
  obtain ⟨j,hj⟩ := Finset.card_pos.mp h
  have hne := (Finset.mem_erase.mp hj).1
  have hs : Finset.univ.erase i ≠ Finset.univ.erase j := by
    intro he
    rw [he] at hj
    exact Finset.notMem_erase _ _ hj
  have he := F.different G _ hg _ _ _ _ (F.axis_sign i) (F.axis_sign j) hs
  have hp := F.perpendicular C hc hf hd hn G hg j i hne.symm x
  rw [← line_restore F j,LinearMap.add_apply,← sub_sub,map_sub,hp,
    axisLine_apply,map_smul,he,smul_zero,sub_self]

theorem orthogonal_all : G.orthogonal (F.proj (tr K N)) := by
  intro x
  let y := x - F.proj (tr K N) x
  change G.B (F.proj _ x) y = _
  rw [proj_val,map_sum,LinearMap.sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_smul,LinearMap.smul_apply]
  have h : G.B (F.E i) y = 0 := F.perpendicular_all C hc hf hd hn G hg i x
  rw [h,smul_zero]

omit [LinearOrder K] [IsStrictOrderedRing K] hf hd hn hg [Fintype I] [Invertible (2:K)] in
theorem line_background (j : I) : axisLine F j ∈ F.zeroReads C hc j := by
  let A := F.zeroReads C hc j
  let S := (tr K N).smulRight (1 : Square K N)
  have hs : S ∈ A :=
    Algebra.subset_adjoin (show S ∈ F.coefficients C hc j from Or.inr (Or.inl rfl))
  have hl := (F.left_right C hc j _ (F.shared_axis j)).1
  let l := LinearMap.mulLeft K (F.E j)
  have he : axisLine F j = (F.ν j * tr K N 1)⁻¹ • (l * S * l) := by
    apply LinearMap.ext
    intro x
    rw [axisLine_apply,LinearMap.smul_apply,← smul_smul]
    change _ = _ • (F.E j * ((tr K N (F.E j*x)) • (1 : Square K N)))
    rw [mul_smul_comm,mul_one]
  rw [he]
  exact A.smul_mem (A.mul_mem (A.mul_mem hl hs) hl) _

end Family

end
end KSFinal
