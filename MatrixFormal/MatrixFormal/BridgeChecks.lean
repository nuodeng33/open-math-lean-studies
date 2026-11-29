import MatrixFormal.Bridge

open Polynomial MatrixFormal

example : (0 : Mat4 ℚ).charpoly = X ^ 4 :=
  (pow_four_eq_zero_iff_charpoly _).mp (by simp)

example : (1 : Mat4 ℚ).charpoly ≠ X ^ 4 := by
  intro cert
  have h := (pow_four_eq_zero_iff_charpoly _).mpr cert
  simp at h

example (W W' D : Mat4 ℚ) (hw : IsUnit W.det) (hw' : IsUnit W'.det)
    (hd : IsUnit D.det) (cert : ∀ x : ℚ, (x • W - D * W').det = W.det * (x - 1) ^ 4) :
    (1 - D⁻¹ * (W * W'⁻¹)) ^ 4 = 0 :=
  collocation_pow_four_of_pencil W W' D hw hw' hd cert

#print axioms MatrixFormal.collocation_pow_four_of_pencil
