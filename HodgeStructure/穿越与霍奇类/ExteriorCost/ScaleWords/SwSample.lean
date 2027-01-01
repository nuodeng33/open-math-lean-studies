import SwDelta

namespace ScaleWords

variable {K A : Type} [Field K] [AddCommGroup A] [Module K A]
variable {n : ℕ} {f g : K → A}

theorem poly_all [CharZero K] (P : Submodule K A) (p : Poly n f)
    (b : ℕ) (r : ∀ m : ℕ, b<m → f m ∈ P) (t : K) : f t ∈ P := by
  induction n generalizing f b with
  | zero =>
    rw [p t ((↑(b+1:ℕ)):K)]
    exact r _ (by omega)
  | succ n ih =>
    obtain ⟨g,e,h⟩ := p ((↑(b+1:ℕ)):K)
    have h₀ := r (b+1) (by omega)
    have e₀ : ∀ m : ℕ, b+1<m → g m ∈ P := by
      intro m hm
      have ne : (m:K)-(↑(b+1:ℕ):K) ≠ 0 :=
        sub_ne_zero.mpr (fun he => (Nat.ne_of_gt hm) (Nat.cast_injective he))
      have y := P.sub_mem (r m (by omega)) h₀
      rw [h] at y
      have z := P.smul_mem ((m:K)-(↑(b+1:ℕ):K))⁻¹ y
      rwa [inv_smul_smul₀ ne] at z
    have q := P.smul_mem (t-(↑(b+1:ℕ):K)) (ih e (b+1) e₀)
    rw [← h t] at q
    have j := P.add_mem q h₀
    rwa [sub_add_cancel] at j

end ScaleWords
