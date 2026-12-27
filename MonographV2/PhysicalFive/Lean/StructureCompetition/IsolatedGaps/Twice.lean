module

public import StructureCompetition.IsolatedGaps.Forward

/-! Two genuine extensions through degree forty-four leave the open miss untouched. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module
open scoped Polynomial
noncomputable section

variable {P : Prefix} {Y M Z : ℝ[X]} {z β g c : ℝ} {W S R : Reg}

lemma twice (hy : Head .six Y z β g)
    (hs : Program (augment (old P .six) Y) 1 S)
    (hm : M ∈ S) (hd : M.natDegree = 44) (ht : M.coeff 44 = 1)
    (hr : Program S 1 R) (hz : Z ∈ R) (he : Z.natDegree = 56) (hu : Z.coeff 56 = 1) :
    ∃ g', Head .eight Z (z+2*(P.h6+P.d)) (β+2*(P.h5+P.e)) g' := by
  obtain ⟨rfl,hm'⟩ := promote (m := .seven) rfl (starting_base P .six (by decide))
    hy hs hm hd ht
  obtain ⟨_,hz'⟩ := promote (m := .eight) rfl (continued_base P hy.degree) hm' hr hz he hu
  rw [show z + (P.h6 + P.d) + (P.h6 + P.d) = z+2*(P.h6+P.d) by ring,
    show β + (P.h5 + P.e) + (P.h5 + P.e) = β+2*(P.h5+P.e) by ring] at hz'
  exact ⟨_,hz'⟩

theorem two_gates (hw : Basic .six c W) (hs : Program W 1 S)
    (hm : M ∈ S) (hd : M.natDegree = 44) (ht : M.coeff 44 = 1)
    (hr : Program S 1 R) (hz : Z ∈ R) (he : Z.natDegree = 56) (hu : Z.coeff 56 = 1) :
    Next .eight Z := by
  rcases hw.cases_head with ⟨Y,z,g,hy,rfl⟩|⟨Y,z,g,a,hy,ha,rfl⟩
  · obtain ⟨j,hj⟩ := twice hy hs hm hd ht hr hz he hu
    rw [show 0+2*((zeroSlice .six z g).h5+(zeroSlice .six z g).e) = 0 by simp [zeroSlice]] at hj
    exact Or.inl ⟨_,j,hj⟩
  obtain ⟨j,hj⟩ := twice hy hs hm hd ht hr hz he hu
  have hβ : 1+2*((normal .six z g a).h5+(normal .six z g a).e) = 1 := by simp [normal]
  have hh : z+2*((normal .six z g a).h6+(normal .six z g a).d) = -2*z^2-z-2*a := by
    linarith only [normal_shift .six z g a]
  rw [hh,hβ] at hj
  exact Or.inr ⟨_,j,hj,by nlinarith [sq_nonneg (4*z+1)]⟩

lemma normalize_member {n : ℕ} (hm : M ∈ S) (hd : M.natDegree = n) (hn : 0 < n) :
    ∃ N ∈ S, N.natDegree = n ∧ N.coeff n = 1 := by
  have h : M ≠ 0 := fun e => by rw [e,natDegree_zero] at hd;omega
  have hv : M.coeff n ≠ 0 := by rw [← hd,coeff_natDegree];exact leadingCoeff_ne_zero.mpr h
  refine ⟨(M.coeff n)⁻¹ • M,S.smul_mem _ hm,?_,?_⟩
  · rw [natDegree_smul _ (inv_ne_zero hv),hd]
  rw [smul_eq_C_mul,coeff_C_mul,inv_mul_cancel₀ hv]

theorem two_gates_covered (hw : Basic .six c W) (hs : Program W 1 S)
    (hm : M ∈ S) (hd : M.natDegree = 44)
    (hr : Program S 1 R) (hz : Z ∈ R) (he : Z.natDegree = 56) (hu : Z.coeff 56 = 1)
    (d : ℝ) : Covered .eight d Z := by
  obtain ⟨N,hN,h₁,h₂⟩ := normalize_member hm hd (by decide)
  exact (two_gates hw hs hN h₁ h₂ hr hz he hu).covered d

end

end StructureCompetition.IsolatedGaps
