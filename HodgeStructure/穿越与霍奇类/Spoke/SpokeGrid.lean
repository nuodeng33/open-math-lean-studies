import SpokeRegular

namespace LocalArity
open Finset
noncomputable section
variable {R : Type*} [CommRing R] {x y : R} {i j u v d n : ℕ}

theorem expand_pair {I : Ideal R} {a t : R} (ha : a ∈ pair x y ^ n)
    (h : ∀ i j : ℕ, i+j = n → t * (x^i*y^j) ∈ I) : t*a ∈ I := by
  induction n generalizing a t with
  | zero =>
    have ht := h 0 0 rfl
    simp only [pow_zero,mul_one] at ht
    exact Ideal.mul_mem_right _ _ ht
  | succ n ih =>
    obtain ⟨b,hb,c,rfl⟩ := step n ha
    rw [mul_add,←mul_assoc,←mul_assoc]
    apply I.add_mem
    · apply ih hb
      intro i j he
      have ht := h (i+1) j (by omega)
      rwa [pow_succ',mul_assoc x,← mul_assoc t] at ht
    · apply Ideal.mul_mem_right
      simpa only [pow_zero,one_mul] using h 0 (n+1) (by omega)

theorem count_bound (hu : 0 < u) (hv : 0 < v)
    (h : d * max u v + u + v ≤ i+j+1) : d+1 ≤ i/u+j/v := by
  by_contra! hz
  have hb := (show i/u+j/v ≤ d by omega)
  have ha := Nat.mul_le_mul_right (max u v) hb
  rw [Nat.add_mul] at ha
  have he := Nat.mul_le_mul_left (i/u) (le_max_left u v)
  have hf := Nat.mul_le_mul_left (j/v) (le_max_right u v)
  have h1 := Nat.mod_add_div i u
  have h2 := Nat.mod_add_div j v
  rw [Nat.mul_comm u] at h1
  rw [Nat.mul_comm v] at h2
  have h3 := Nat.mod_lt i hu
  have h4 := Nat.mod_lt j hv
  omega

theorem grid (x y : R) (hu : 0 < u) (hv : 0 < v)
    (h : d * max u v + u + v ≤ n+1) :
    pair x y ^ n ≤ pair (x^u) (y^v) ^ (d+1) := by
  intro a ha
  rw [← one_mul a]
  apply expand_pair ha
  intro i j he
  rw [one_mul]
  have hl := count_bound hu hv (i := i) (j := j) (d := d) (by rw [he]; exact h)
  apply (Ideal.pow_le_pow_right hl :
    pair (x^u) (y^v) ^ (i/u+j/v) ≤ pair (x^u) (y^v) ^ (d+1))
  rw [pow_add]
  apply Ideal.mul_mem_mul
  · apply Ideal.mem_of_dvd _ _ (Ideal.pow_mem_pow (first _ _) _)
    rw [← pow_mul]
    exact pow_dvd_pow _ (Nat.mul_div_le i u)
  · apply Ideal.mem_of_dvd _ _ (Ideal.pow_mem_pow (second _ _) _)
    rw [← pow_mul]
    exact pow_dvd_pow _ (Nat.mul_div_le j v)

end
end LocalArity
