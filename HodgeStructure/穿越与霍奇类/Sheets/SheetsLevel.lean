import SheetsScalar

namespace IntegralSheets
open Matrix Finset
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {κ : Type*} [Fintype κ] {L : Submodule ℤ (ι → ℤ)} {M : Matrix ι κ ℤ}

omit [Fintype ι] [DecidableEq ι] in
theorem square_scale (x : ι → ℤ) (a b : ℤ) :
    a • square (b • x) = (a*b) • (b • square x) := by
  ext i j
  simp only [square, Matrix.smul_apply,vecMulVec_apply,Pi.smul_apply,smul_eq_mul]
  ring

omit [Fintype ι] [DecidableEq ι] in
theorem turn (hm : frame L M) {D : ℕ} (hd : 0 < D) (t : ℕ) (ht : t ∣ D) :
    accepts (divisibleCols M (D : ℤ)) (through M (D : ℤ) (exactly L D)) (t : ℤ) := by
  intro v h
  have hp : (t : ℤ) ≠ 0 := by exact_mod_cast (Nat.pos_of_dvd_of_pos ht hd).ne'
  obtain ⟨b,hb⟩ := ht
  have hx : (D : ℤ) = (t : ℤ)*(b : ℤ) := by rw [hb,Nat.cast_mul]
  obtain ⟨x,he⟩ := h
  rw [mulVec_smul,hx,mul_smul] at he
  have hmx := remove_int hp he
  have hxL : (b : ℤ) • x ∈ L := (hm.2 _).mpr ⟨v,hmx⟩
  have hbd : b ∣ D := by rw [hb]; exact dvd_mul_left _ _
  refine ⟨_,receives L D b hbd x hxL,?_⟩
  rw [Matrix.mul_smul, Matrix.smul_mul, sandwich_square, hmx, square_scale,← hx]

omit [Fintype ι] [DecidableEq ι] in
theorem transfer [DecidableEq κ] (hm : frame L M) {D : ℕ} (hd : 0 < D)
    {A : Tab ι} (ha : A ∈ plane L) (hh : (D : ℤ) • A ∈ exactly L 1) :
    A ∈ exactly L D := by
  obtain ⟨B,hs,he⟩ := change_frame hm hh
  obtain ⟨N,hN⟩ := divisible hm ha hs he
  obtain ⟨A',ha',hc⟩ := generate hd (initial M _) (turn hm hd) B hs (test_columns hN)
  have hz : (D : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  exact (remove_factor hz (hc.symm.trans he)) ▸ ha'

omit [Fintype ι] [DecidableEq ι] in
theorem cap {D : ℕ} {A : Tab ι} (ha : A ∈ exactly L D) :
    (D : ℤ) • A ∈ exactly L 1 := by
  induction ha using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨a,v,⟨b,rfl⟩,hv,rfl⟩ := h
    rw [mul_comm a b,Nat.cast_mul,←square_scale]
    exact (exactly L 1).smul_mem _ (low L _ hv)
  | zero => rw [smul_zero]; exact (exactly L 1).zero_mem
  | add _ _ _ _ ih ij =>
    rw [smul_add]
    exact (exactly L 1).add_mem ih ij
  | smul _ _ _ ih =>
    rw [smul_comm]
    exact (exactly L 1).smul_mem _ ih

omit [DecidableEq ι] in
theorem exact_level {D : ℕ} (hd : 0 < D) (A : Tab ι) :
    A ∈ exactly L D ↔ A ∈ plane L ∧ (D : ℤ) • A ∈ exactly L 1 := by
  obtain ⟨M,hm⟩ := make_frame L
  exact ⟨fun h => ⟨inside L D h,cap h⟩,fun h => transfer hm hd h.1 h.2⟩

end
end IntegralSheets
