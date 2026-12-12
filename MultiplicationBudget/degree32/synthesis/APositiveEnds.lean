import Mathlib.Tactic

namespace MF25.APositiveEnds

/-- Expansion along the first row, with rows p, q and b. -/
noncomputable def det3 (pa pl pz qa ql qz ba bl bz : ℝ) : ℝ :=
  pa * (ql*bz - qz*bl) - pl * (qa*bz - qz*ba) + pz * (qa*bl - ql*ba)

theorem cofactor_sign (pa pl pz qa ql qz ba bl bz U z m : ℝ) :
    -(2*U*z*m) * det3 pa pl pz ba bl bz (z*qa) (z*ql) (z*qz) =
      2*U*z^2*m * det3 pa pl pz qa ql qz ba bl bz := by
  unfold det3
  ring

theorem orientation (z U Q A m j : ℝ) (hz : 0 < z) (hu : U ≠ 0)
    (hq : Q ≠ 0) (ha : A < 0) :
    (A/(U*z^11*Q^4))*(2*U*z^2*m*j) > 0 ↔ m*j < 0 := by
  have he : (A/(U*z^11*Q^4))*(2*U*z^2*m*j) = (2*A)*(m*j)/(z^9*Q^4) := by
    field_simp
  have hp : 0 < z^9*Q^4 := by positivity
  have hn : 2*A < 0 := mul_neg_of_pos_of_neg (by norm_num) ha
  rw [he, gt_iff_lt, lt_div_iff₀ hp, zero_mul, mul_pos_iff]
  simp [hn, not_lt_of_ge hn.le]

theorem index_relations (L M T F Jp Jn H K I : ℤ)
    (hp : 2*Jp = 1-L-M) (hn : 2*Jn = 1-L+M) (ht : 2*T = F-M)
    (hip : I = Jp-T+H) (hin : I = Jn+T+K) :
    2*(Jp-T) = 1-L-F ∧ 2*(Jn+T) = 1-L+F ∧ H-K = F ∧ |F| ≤ |H| + |K| := by
  have he : H-K = F := by omega
  exact ⟨by omega, by omega, he, by rw [← he]; exact abs_sub H K⟩

theorem count : (46 + 9*10 + 3 + 9 : ℕ) = 148 := by decide

#print axioms cofactor_sign
#print axioms orientation
#print axioms index_relations
#print axioms count

end MF25.APositiveEnds
