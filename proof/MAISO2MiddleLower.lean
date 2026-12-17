module

public import MAISO2Packing
public import MAISO2Midpoint

@[expose] public section

/-! Theorem 3, Ω(b⁻²) even at nonzero excess allowed up to a fixed
fraction of the gap. We use the same second-moment converse as §3. -/
open Set MeasureTheory Filter
open scoped BigOperators Classical Topology
namespace MAIS.O2.Scalar
noncomputable section
open MAIS.O2.Radius MAIS.O2.Sparse

variable {x y t a c δ B : ℝ}

variable {ζ e γ : ℝ} {n : ℕ}

theorem strict_gap (hb : 0 < B) (hd : 0 ≤ δ) (hlt : δ < B/2) :
    width B δ < 2*B := by
  obtain ⟨_,h,hfit⟩ := width_sharp hb hd
  refine h.lt_of_ne ?_
  intro he
  rw [he,show B-2*B = -B by ring] at hfit
  have h0 := hfit 0 ⟨by linarith,hb.le⟩
  rw [abs_zero] at h0
  linarith [mul_lt_mul_of_pos_right hlt hb]

theorem pair_tangent {X : Fin 2 → Theta} (hd : dist (X 0) (X 1) = B)
    (he : 0 ≤ e) (hu : e ≤ 1) (a : Report ScalarRows) (v : Fin 2 → ℝ) :
    probeSum 1 (-e) v (fun j => cost () (X j) a) ≤ 2-(2*e-e^2)*B := by
  have hh (j : Fin 2) : probe 1 (-e) (v j) (cost () (X j) a) ≤
      1-(2*e-e^2)*cost () (X j) a := by
    apply (probe_le _ _ _ _).trans
    obtain ⟨hl,hu'⟩ := cost_bounds () (X j) a
    linarith only [mul_nonneg (sq_nonneg e) (mul_nonneg hl (sub_nonneg.mpr hu'))]
  have ht := pair_triangle () (X 0) (X 1) a
  rw [hd] at ht
  have hp : 0 ≤ 2*e-e^2 := by nlinarith
  rw [probeSum,Fin.sum_univ_two]
  linarith only [hh 0,hh 1,mul_le_mul_of_nonneg_left ht hp]

theorem gap_test (hb : 0 < B) (hu : B < 1) (hd : 0 ≤ δ)
    (he : 0 < e) (he' : e ≤ 1) (hz : ζ ∈ Ico (0:ℝ) (1/2))
    (hr : R (experiment (interval B) guess δ) ζ n ≤ B/2-e) :
    Real.log (1+e^2) ≤ n*(1-2*ζ)^2 := by
  let u := θ (-B) ⟨by linarith,by linarith⟩
  let w := θ B ⟨by linarith,hu.le⟩
  let X : Fin 2 → Theta := ![u,w]
  have hx (j : Fin 2) : X j ∈ interval B () := by
    change coord (X j) ∈ Icc _ _
    fin_cases j <;> simp [X,u,w,coord_θ] <;> linarith
  have hdist : dist (X 0) (X 1) = B := by
    change dist u w = B
    rw [dist_coord,show coord w = B from coord_θ _,show coord u = -B from coord_θ _,
      abs_of_nonneg (by linarith : 0 ≤ B- -B)]
    ring
  let D := 2-(2*e-e^2)*B
  have hfirst : 2*e-e^2 ≤ 1 := by nlinarith [sq_nonneg (1-e)]
  have hD : 0 < D := by unfold D; linarith [mul_le_mul_of_nonneg_right hfirst hb.le]
  have hle : D ≤ 2 := sub_le_self _ (mul_nonneg (by nlinarith) hb.le)
  have hs := risk_probe guess hd hz n () X hx 1 (-e) D 1 (by linarith) hD.le zero_le_one
    (fun a v _ => pair_tangent hdist he.le he' a v)
  rw [Fintype.card_fin,Nat.cast_ofNat] at hs
  apply log_information (by positivity)
  apply le_of_mul_le_mul_right _ hD
  unfold probe at hs
  apply le_trans _ hs
  linarith only [mul_le_mul_of_nonneg_left hr he.le,
    mul_le_mul_of_nonneg_left hle (sq_nonneg e),
    mul_le_mul_of_nonneg_left hu.le (sq_nonneg e),
    show D = 2-(2*e-e^2)*B from rfl,sq_nonneg e]

theorem near_floor_lower (hb : 0 < B) (hu : B < 1) (hd : 0 ≤ δ) (hlt : δ < B/2) :
    ∃ g c : ℝ, 0 < g ∧ 0 < c ∧ ∀ γ ≤ g, ∀ ζ ∈ Ico (0:ℝ) (1/2), ∀ n : ℕ,
      R (experiment (interval B) guess δ) ζ n ≤ F (interval B) guess δ+γ →
      c / (1-2*ζ)^2 ≤ (n:ℝ) := by
  let g := (2*B-width B δ)/8
  have hp : 0 < g := by unfold g; linarith [strict_gap hb hd hlt]
  have hl : g ≤ 1 := by unfold g; linarith [(width_sharp hb hd).1]
  refine ⟨g,Real.log (1+g^2),hp,Real.log_pos (by nlinarith),?_⟩
  intro γ hg ζ hz n hr
  apply (div_le_iff₀ (sq_pos_of_pos (by linarith [hz.2] : 0 < 1-2*ζ))).mpr
  apply gap_test hb hu hd hp hl hz
  rw [floor_eq hb hu.le hd] at hr
  unfold g at *
  linarith

#print axioms near_floor_lower

end
end MAIS.O2.Scalar
