module

public import LogRank.PhotonFilterPull
public import LogRank.PhotonQubitBase
public import LogRank.TransportBlocks

/-! An exact common sign readout factors the successful branch into a
two-dimensional signal and a unit vector that may depend on the row. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Photon

open Finset Matrix Angle Real
open scoped Classical
variable {X I J : Type} [Fintype I] [Fintype J] {a : ℝ}

def signal (z : X → I → ℝ) (u : X → J → ℝ) : Matrix X (J ⊕ I) ℝ :=
  Matrix.of fun x => (1 / √2) • Sum.elim (u x) (z x)

theorem signal_unit (z : X → I → ℝ) (u : X → J → ℝ)
    (hz : ∀ x, z x ⬝ᵥ z x = 1) (hu : ∀ x, u x ⬝ᵥ u x = 1) (x : X) :
    signal z u x ⬝ᵥ signal z u x = 1 := by
  have hp : Sum.elim (u x) (z x) ⬝ᵥ Sum.elim (u x) (z x) = 2 := by
    simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    change (u x ⬝ᵥ u x) + (z x ⬝ᵥ z x) = 2
    rw [hz, hu, one_add_one_eq_two]
  change ((1/√2:ℝ) • _) ⬝ᵥ ((1/√2:ℝ) • _) = _
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hp, ← mul_assoc,
    ← sq, div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

def extractor (L : Matrix J I ℝ) (c : ℝ) : Matrix (J × Bool) (J ⊕ I) ℝ :=
  Matrix.of fun x =>
    if x.2 then Sum.elim 0 (c • L x.1) else Sum.elim (Pi.single x.1 1) 0

private theorem extract_true (L : Matrix J I ℝ) (c : ℝ) (x : J ⊕ I → ℝ) (j : J) :
    (extractor L c *ᵥ x) (j,true) = c * (L *ᵥ (fun i => x (.inr i))) j := by
  simp [extractor, mulVec, dotProduct, Fintype.sum_sum_type, mul_assoc, Finset.mul_sum]

private theorem extract_false (L : Matrix J I ℝ) (c : ℝ) (x : J ⊕ I → ℝ) (j : J) :
    (extractor L c *ᵥ x) (j,false) = x (.inl j) := by
  simp [extractor, mulVec, dotProduct, Pi.single_apply, ite_mul]

theorem extractor_bound (L : Matrix J I ℝ) (ha : 1 ≤ a)
    (hl : ∀ v, (L *ᵥ v) ⬝ᵥ (L *ᵥ v) ≤ a * (v ⬝ᵥ v)) :
    Halo.bounded (extractor L (1/√a)) 1 := by
  intro x
  let y (i : I) := x (.inr i)
  have ha' := zero_lt_one.trans_le ha
  have he : (1 / √a)^2 * ((L *ᵥ y) ⬝ᵥ (L *ᵥ y)) ≤ y ⬝ᵥ y := by
    apply le_trans (mul_le_mul_of_nonneg_left (hl y) (sq_nonneg _))
    rw [div_pow, Real.sq_sqrt ha'.le, one_pow, ← mul_assoc, one_div, inv_mul_cancel₀ ha'.ne',
      one_mul]
  rw [one_mul, dotProduct, Fintype.sum_prod_type_right, Fintype.sum_bool,
    dotProduct, Fintype.sum_sum_type, add_comm]
  simp only [extract_true, extract_false, mul_mul_mul_comm (1/√a) _ (1/√a), ← sq (1/√a),
    ← Finset.mul_sum]
  exact add_le_add le_rfl he

def marker (s : ℝ) (u : J → ℝ) (x : J × Bool) : ℝ :=
  (1/√2)*u x.1 * (if x.2 then s else 1)

theorem extract_signal (z : X → I → ℝ) (u : X → J → ℝ)
    (L : Matrix J I ℝ) (c s : ℝ) (x : X) (h : L *ᵥ z x = s • u x) :
    extractor L c *ᵥ signal z u x = marker (c*s) (u x) := by
  funext ⟨j,b⟩
  change (extractor L c *ᵥ ((1/√2:ℝ) • Sum.elim (u x) (z x))) (j,b) = _
  rw [mulVec_smul, Pi.smul_apply, smul_eq_mul]
  cases b
  · rw [extract_false]
    simp [marker]
  rw [extract_true]
  change (1/√2) * (c * (L *ᵥ z x) j) = _
  rw [h, Pi.smul_apply, smul_eq_mul]
  simp only [marker, ite_true]
  ring

theorem marker_form (s : ℝ) (u : J → ℝ) (hu : u ⬝ᵥ u = 1)
    (H : Matrix Bool Bool ℝ) :
    marker s u ⬝ᵥ Angle.liftM J H *ᵥ marker s u = (qubit s * H).trace := by
  have he (j : J) (b : Bool) :
      (Angle.liftM J H *ᵥ marker s u) (j,b) =
        ∑ d : Bool, H b d * marker s u (j,d) := by
    simp [mulVec, dotProduct, Fintype.sum_prod_type_right, Angle.liftM, ite_mul]
  rw [dotProduct, Fintype.sum_prod_type, trace_mul_comm]
  calc
    _ = ∑ j, u j * u j * (H * qubit s).trace := by
      apply sum_congr rfl
      intro j _
      simp only [trace, diag_apply, Matrix.mul_apply, he, Finset.mul_sum]
      apply sum_congr rfl
      intro b _
      apply sum_congr rfl
      intro d _
      simp only [marker, qubit, of_apply]
      rw [show ∀ a b c d e : ℝ, (a*b*c)*(d*(a*b*e)) = a^2*b*b*d*c*e by
        intros; ring, div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
      ring
    _ = _ := by
      rw [← Finset.sum_mul]
      change (u ⬝ᵥ u) * _ = _
      rw [hu, one_mul]

theorem marker_norm (s : ℝ) (u : J → ℝ) (hu : u ⬝ᵥ u = 1) :
    marker s u ⬝ᵥ marker s u = (qubit s).trace := by
  have h : Angle.liftM J (1 : Matrix Bool Bool ℝ) = 1 := by
    ext ⟨i,b⟩ ⟨j,d⟩
    by_cases hi : i = j <;> simp [Angle.liftM, Matrix.one_apply, hi]
  have hh := marker_form s u hu 1
  rwa [h, one_mulVec, Matrix.mul_one] at hh

end LogRank.Photon
