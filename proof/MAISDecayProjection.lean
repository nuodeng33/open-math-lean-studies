module

public import MAISDecaySchur

@[expose] public section

/-! Reduce the full three-index correlation to one normalized character
pairing in the error coordinate. The denominator remains the real tensor
norm of the original neural network. -/
namespace MAIS.CosetSelection
open MAIS.Decay
noncomputable section
variable {ι : Type*} [Fintype ι] {x : Weights ι S5} {f : S5 → ℝ}

/-- The hypothesis fixes raw scores, not correlation values. -/
def realizes (x : Weights ι S5) (f : S5 → ℝ) :=
  ∀ a b c, networkLogits x.1 x.2.1 x.2.2 a b c = f (error a b c)

def pairing (f : S5 → ℝ) (χ : S5 → ℂ) := charPair (fun s => (f s : ℂ)) χ

theorem realizes.center (hx : realizes x f) (hm : ∑ s, f s = 0) (a b c : S5) :
    centered x a b c = f (error a b c) := by
  have hs : (∑ d, f (error a b d)) = ∑ s, f s :=
    Fintype.sum_equiv (errorEquiv a b) _ _ (fun _ => rfl)
  unfold centered Decay.center mean
  simp only [hx _ _ _,hs,hm,zero_div,sub_zero]

theorem realizes.tensor (hx : realizes x f) (hm : ∑ s, f s = 0) :
    tensorNorm x = Real.sqrt ((∑ s, f s ^ 2) / 120) := by
  have hs (a b : S5) : (∑ d, f (error a b d)^2) = ∑ s, f s^2 :=
    Fintype.sum_equiv (errorEquiv a b) _ _ (fun _ => rfl)
  unfold tensorNorm tableMean mean
  simp only [hx.center hm,hs,Finset.sum_const, Finset.card_univ,nsmul_eq_mul,order_s5]
  congr 1
  norm_num
  ring

theorem realizes.tensor_bounds (hx : realizes x f) (hm : ∑ s, f s = 0)
    (h0 : 0 < f 1) {M : ℝ} (hM : ∀ s, |f s| < M) :
    0 < tensorNorm x ∧ tensorNorm x < M := by
  rw [hx.tensor hm]
  have hpos : 0 < ∑ s, f s ^ 2 :=
    Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨1,Finset.mem_univ _,by positivity⟩
  have hm' := (abs_nonneg _).trans_lt (hM 1)
  refine ⟨by positivity, (Real.sqrt_lt (by positivity) hm'.le).mpr ?_⟩
  have h : (∑ s, f s^2) < ∑ _ : S5, M^2 :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun s _ => sq_lt_sq.mpr
      (by rw [abs_of_pos hm']; exact hM s))
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,order_s5] at h
  norm_num at h
  linarith

theorem realizes.project (hx : realizes x f) (hm : ∑ s, f s = 0)
    {χ : S5 → ℂ} (hχ : χ ∈ irreducibles S5) :
    characterBeta x χ = star (pairing f χ) / tensorNorm x := by
  obtain ⟨V,hV,rfl⟩ := hχ
  have he (a b c : S5) : V.character (a*b*c⁻¹) = V.character (error a b c)⁻¹ := by
    rw [← V.char_conj (error a b c)⁻¹ a]
    simp [error,mul_assoc]
  have hs (a b : S5) :
      (∑ c, (f (error a b c) : ℂ) * star (V.character (error a b c)⁻¹)) =
        star (∑ s, (f s : ℂ) * V.character s⁻¹) := by
    rw [star_sum]
    apply Fintype.sum_equiv (errorEquiv a b)
    intro c
    simp [errorEquiv,star_mul,mul_comm]
  unfold characterBeta pairing charPair
  simp only [hx.center hm,he,hs,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,order_s5,
    star_mul,star_inv₀,star_natCast]
  rw [div_eq_mul_inv,div_eq_mul_inv,mul_inv_rev]
  ring

theorem pairing_add (u v : S5 → ℝ) (χ : S5 → ℂ) :
    pairing (fun s => u s + v s) χ = pairing u χ + pairing v χ := by
  simp only [pairing,charPair,Complex.ofReal_add,add_mul,Finset.sum_add_distrib,mul_add]

theorem pairing_smul (a : ℝ) (u : S5 → ℝ) (χ : S5 → ℂ) :
    pairing (fun s => a * u s) χ = (a:ℂ) * pairing u χ := by
  simp only [pairing,charPair,Complex.ofReal_mul,mul_assoc,← Finset.mul_sum]
  ring

theorem pairing_mean_zero (h : pairing f 1 = 0) : ∑ s, f s = 0 := by
  simp only [pairing,charPair,Pi.one_apply,mul_one,order_s5] at h
  have h' := (mul_eq_zero.mp h).resolve_left (by norm_num)
  exact_mod_cast h'

section
variable {X : Type} [MulAction S5 X] [Fintype X] [DecidableEq X]

def marker (x : X) (s : S5) : ℝ :=
  (if s • x = x then 1 else 0) - 1 / (Fintype.card X : ℝ)

private theorem marker_conj (x : X) (a : S5) {χ : S5 → ℂ} (hχ : χ ∈ irreducibles S5) :
    pairing (marker (a • x)) χ = pairing (marker x) χ := by
  obtain ⟨V,hV,rfl⟩ := hχ
  unfold pairing charPair
  congr 1
  symm
  apply Fintype.sum_equiv (MulAut.conj a).toEquiv
  intro s
  have hc : (a*s*a⁻¹) • (a • x) = a • x ↔ s • x = x := by
    rw [mul_smul,inv_smul_smul,mul_smul]
    exact (MulAction.injective a).eq_iff
  have he : (MulAut.conj a).toEquiv s = a*s*a⁻¹ := rfl
  simp only [he,marker,hc,mul_inv_rev,inv_inv,
    ← mul_assoc,V.char_conj]

theorem marker_share (x : X) (ht : ∀ y, ∃ a : S5, a • x = y)
    {χ : S5 → ℂ} (hχ : χ ∈ irreducibles S5) :
    pairing (marker x) χ =
      charPair ((permFD X).character - 1) χ / Fintype.card X := by
  letI : Nonempty X := ⟨x⟩
  have hn : (Fintype.card X : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have he (y : X) : pairing (marker y) χ = pairing (marker x) χ := by
    obtain ⟨a,rfl⟩ := ht y
    exact marker_conj _ _ hχ
  have hs (s : S5) : (∑ y : X, (marker y s : ℂ)) = ((permFD X).character - 1) s := by
    simp only [marker,Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_natCast,
      Complex.ofReal_one,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      Pi.sub_apply,Pi.one_apply,permFD_char,fixedX,Nat.cast_sum]
    rw [mul_one_div_cancel hn]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> simp
  apply (eq_div_iff hn).mpr
  rw [mul_comm,← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const]
  calc
    _ = ∑ y : X, pairing (marker y) χ := by simp_rw [he]
    _ = _ := by
      simp only [pairing,charPair,← Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul,hs]
end

#print axioms realizes.project
#print axioms realizes.tensor_bounds
#print axioms marker_share
end
end MAIS.CosetSelection
