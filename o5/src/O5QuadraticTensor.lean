module

public import O5QuadraticCharacters

@[expose] public section

/-! Exact normalized quadratic logit witness, with all finite sums over
the true group law, not a hypothesized attenuation bound. -/
open Set Finset MAIS.SelectionSupport MAIS.SelectionNonzeroLimit
namespace MAIS.O5Regular
noncomputable section
variable {G : Type} [Group G] [Fintype G] [DecidableEq G]

def spike (a : G) : ℝ := if a=1 then 1 else 0
def gateSquare (a b : G) : ℝ := spike a + spike b + 2*spike a*spike b
def witnessTable (S : Finset (Key G)) : LogitTable G :=
  fun a b c => gateSquare a b * witnessReadout S c

omit [Fintype G] in
theorem square_spikes (a b : G) :
    (spike a + spike b)^2 = gateSquare a b := by
  by_cases ha : a=1 <;> by_cases hb : b=1 <;> norm_num [gateSquare,spike,ha,hb]

theorem gate_square_sum :
    (∑ a : G, ∑ b : G, gateSquare a b ^ 2) = 2*(Fintype.card G : ℝ)+14 := by
  have h (a b : G) : gateSquare a b ^ 2 = spike a + spike b + 14*spike a*spike b := by
    unfold gateSquare spike
    split_ifs <;> norm_num
  have hs : ∑ a : G, spike a = 1 := by simp [spike]
  have hA : (∑ a : G, ∑ _ : G, spike a) = (Fintype.card G : ℝ) := by
    simp [Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum,hs]
  have hB : (∑ _ : G, ∑ b : G, spike b) = (Fintype.card G : ℝ) := by
    simp [hs]
  have hC : (∑ a : G, ∑ b : G, 14*spike a*spike b) = 14 := by
    simp [← Finset.mul_sum,hs]
  simp only [h,Finset.sum_add_distrib,hA,hB,hC]
  ring

theorem witness_norm_sq (S : Finset (Key G)) :
    logitNorm (witnessTable S)^2 =
      (2*(Fintype.card G : ℝ)+14)*(selected S).card / (Fintype.card G : ℝ)^2 := by
  let g : ℝ := Fintype.card G
  have hg : g ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold logitNorm
  rw [Real.sq_sqrt (by positivity)]
  simp_rw [witnessTable,mul_pow,← Finset.mul_sum,readout_square_sum,← Finset.sum_mul,gate_square_sum]
  change _ / g^3 = _
  field_simp
  ring

private theorem sum_spike (f : G → ℂ) : ∑ i, (spike i : ℂ) * f i = f 1 := by
  simp [spike,apply_ite]

private theorem sum_char_left (j : Species G) (b c : G) :
    ∑ a, star (j.val (a*b*c⁻¹)) = 0 := by
  rw [← star_sum]
  calc
    _ = star (∑ d, j.val d) := by
      congr 1
      exact Fintype.sum_equiv (Equiv.mulRight (b*c⁻¹)) _ _ (fun _ => by simp [mul_assoc])
    _ = 0 := by rw [sum_species_zero,star_zero]

private theorem sum_char_right (j : Species G) (a c : G) :
    ∑ b, star (j.val (a*b*c⁻¹)) = 0 := by
  rw [← star_sum]
  calc
    _ = star (∑ d, j.val d) := by
      congr 1
      exact Fintype.sum_equiv ((Equiv.mulLeft a).trans (Equiv.mulRight c⁻¹)) _ _ (fun _ => rfl)
    _ = 0 := by rw [sum_species_zero,star_zero]

private theorem readout_inverse (S : Finset (Key G)) (j : Species G) :
    (∑ c, (witnessReadout S c : ℂ) * star (j.val c⁻¹)) =
      (Fintype.card G : ℂ) * if j ∈ selected S then 1 else 0 := by
  obtain ⟨V,hV,hVχ⟩ := ((chars_iff G j.val).mp j.2).1
  have h (c : G) : star (j.val c⁻¹) = j.val c := by
    rw [← hVχ,character_inv_eq_star,star_star]
  calc
    _ = star (∑ c, (witnessReadout S c : ℂ) * star (j.val c)) := by
      rw [star_sum]
      apply Finset.sum_congr rfl
      intro c _
      rw [h,star_mul,star_star,Complex.star_def,Complex.conj_ofReal,mul_comm]
    _ = _ := by rw [readout_character_pairing]; split_ifs <;> simp

theorem witness_pairing (S : Finset (Key G)) (j : Species G) :
    characterPairing (witnessTable S) j.val =
      if j ∈ selected S then (2:ℂ)/(Fintype.card G : ℂ)^2 else 0 := by
  classical
  let f (a b c : G) := (witnessReadout S c : ℂ) * star (j.val (a*b*c⁻¹))
  have hL : ∑ a, ∑ b, ∑ c, (spike a : ℂ) * f a b c = 0 := by
    have h (a : G) : ∑ b, ∑ c, (spike a : ℂ) * f a b c = 0 := by
      rw [Finset.sum_comm]
      simp only [f,← mul_assoc,← Finset.mul_sum,sum_char_right,mul_zero,Finset.sum_const_zero]
    simp only [h,Finset.sum_const_zero]
  have hR : ∑ a, ∑ b, ∑ c, (spike b : ℂ) * f a b c = 0 := by
    rw [Finset.sum_comm]
    have h (b : G) : ∑ a, ∑ c, (spike b : ℂ) * f a b c = 0 := by
      rw [Finset.sum_comm]
      simp only [f,← mul_assoc,← Finset.mul_sum,sum_char_left,mul_zero,Finset.sum_const_zero]
    simp only [h,Finset.sum_const_zero]
  have hC : (∑ a, ∑ b, ∑ c, 2*(spike a : ℂ)*(spike b : ℂ)*f a b c) =
      2*(Fintype.card G : ℂ)* (if j ∈ selected S then 1 else 0) := by
    simp_rw [mul_assoc,← Finset.mul_sum,sum_spike]
    simp only [f,one_mul,readout_inverse,mul_assoc]
  have hsplit (a b c : G) : (witnessTable S a b c : ℂ) * star (j.val (a*b*c⁻¹)) =
      (spike a : ℂ)*f a b c + (spike b : ℂ)*f a b c + 2*(spike a : ℂ)*(spike b : ℂ)*f a b c := by
    unfold witnessTable gateSquare f
    push_cast
    ring
  unfold characterPairing
  change (∑ a, ∑ b, ∑ c, (witnessTable S a b c : ℂ) * star (j.val (a*b*c⁻¹))) / _ = _
  simp only [hsplit,Finset.sum_add_distrib,hL,hR,hC,zero_add]
  by_cases hj : j ∈ selected S
  · simp only [hj,if_true,mul_one]
    have hg : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp
  · simp [hj]

end
end MAIS.O5Regular
#print axioms MAIS.O5Regular.witness_norm_sq
#print axioms MAIS.O5Regular.witness_pairing
