import SheetsSection

namespace IntegralSheets
open Matrix Finset
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev Tab (ι : Type*) := Matrix ι ι ℤ

def square (v : ι → ℤ) : Tab ι := vecMulVec v v

def blend (u v : ι → ℤ) : Tab ι := square (u+v) - square u - square v

variable {L : Submodule ℤ (ι → ℤ)} {S : Submodule ℤ (Tab ι)}

def accepts (L : Submodule ℤ (ι → ℤ)) (S : Submodule ℤ (Tab ι)) (a : ℤ) : Prop :=
  ∀ (v : ι → ℤ), a • v ∈ L → a • square v ∈ S

omit [Fintype ι] [DecidableEq ι] in
theorem blend_eq (u v : ι → ℤ) :
    blend u v = vecMulVec u v + vecMulVec v u := by
  ext i j
  simp only [blend,square,Matrix.sub_apply,Matrix.add_apply,Pi.add_apply,vecMulVec_apply]
  ring

omit [Fintype ι] [DecidableEq ι] in
theorem two_columns {a : ℤ} (h : accepts L S a) {u v : ι → ℤ}
    (hu : a • u ∈ L) (hv : a • v ∈ L) :
    a • blend u v ∈ S := by
  have hs : a • (u+v) ∈ L := by rw [smul_add]; exact L.add_mem hu hv
  rw [blend, smul_sub, smul_sub]
  exact S.sub_mem (S.sub_mem (h _ hs) (h _ hu)) (h _ hv)

omit [DecidableEq ι] in
theorem linearly (M : Tab ι) {a : ℤ}
    (hc : ∀ i, a • M.col i ∈ L) (v : ι → ℤ) : a • (M *ᵥ v) ∈ L := by
  have eq : M *ᵥ v = ∑ j, v j • M.col j := by
    ext i
    simp only [Matrix.mulVec,dotProduct,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
      Matrix.col_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [eq, Finset.smul_sum]
  exact L.sum_mem fun i _ => by rw [smul_comm a];exact L.smul_mem (v i) (hc i)

omit [DecidableEq ι] in
theorem columns_prod (M N : Tab ι) {a : ℤ}
    (hc : ∀ i, a • M.col i ∈ L) :
    ∀ i, a • (M * N).col i ∈ L := by
  intro i
  have eq : (M * N).col i = M *ᵥ N.col i := by
    ext j
    simp only [Matrix.col_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [eq]
  exact linearly M hc _

end
end IntegralSheets
