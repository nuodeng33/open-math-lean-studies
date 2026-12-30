import SheetsPair

namespace IntegralSheets
open Matrix Finset
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem quotient {p : ℕ} (hp : Nat.Prime p) (C : Tab ι)
    (hc : Cᵀ = C) (hz : reduce p C = 0) :
    ∃ R : Tab ι, Rᵀ = R ∧ C = (p : ℤ) • R := by
  have hd (i j : ι) : (p : ℤ) ∣ C i j := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact congrArg (fun W => W i j) hz
  choose f hf using hd
  let R := Matrix.of f
  have he : C = (p : ℤ) • R := Matrix.ext fun i j => hf i j
  rw [he, transpose_smul] at hc
  have hn : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  refine ⟨R, Matrix.ext fun i j => ?_, he⟩
  exact mul_left_cancel₀ hn (congrArg (fun W => W i j) hc)

theorem step {p : ℕ} (hp : Nat.Prime p) (C : Tab ι) (hc : Cᵀ = C) :
    ∃ (B R : Tab ι), Rᵀ = R ∧ C - C*B*C*(C*B)ᵀ = (p : ℤ) • R := by
  obtain ⟨B,hB⟩ := project hp C hc
  have he : (C - C*B*C*(C*B)ᵀ)ᵀ = C - C*B*C*(C*B)ᵀ := by
    rw [transpose_sub, transpose_mul, transpose_transpose, transpose_mul (C*B) C,
      hc, Matrix.mul_assoc (C*B) C]
  obtain ⟨R,hr,hf⟩ := quotient hp _ he hB
  exact ⟨B,R,hr,hf⟩

omit [Fintype ι] [DecidableEq ι] in
theorem pass {L : Submodule ℤ (ι → ℤ)} {a p : ℤ} {C D R : Tab ι}
    (hc : ∀ i, a • C.col i ∈ L) (hd : ∀ i, a • D.col i ∈ L)
    (he : C - D = p • R) :
    ∀ i, (a*p) • R.col i ∈ L := by
  intro i
  have hn : C.col i - D.col i = p • R.col i := by
    ext j
    exact congrArg (fun W => W j i) he
  rw [mul_smul,← hn, smul_sub]
  exact L.sub_mem (hc i) (hd i)

end
end IntegralSheets
