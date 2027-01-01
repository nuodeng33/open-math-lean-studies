module

public import LogRank.PaneFlowLevel

/-! Choose scalar witnesses on the large response event and estimate every fixed test. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PaneFlow

open Finset Real Matrix Jet Moment
open scoped Classical

variable {H L Z Y : Type} [Fintype H] [Fintype L] [Fintype Z]


variable {K e : ℕ} {T U : Finset Y} {v : Y → H → ℝ} {Q : Matrix Z (H × L) ℝ}

omit [Fintype H] [Fintype L] in
def value (Q : Matrix Z (H × L) ℝ) (z : Z → ℝ) (x : H → ℝ) (y : L → ℝ) :=
  z ⬝ᵥ (Q *ᵥ tens x y)

theorem large_witness {k : ℝ} (hk : 0 < k) (v : Z → ℝ) (hv : k^2 < v ⬝ᵥ v) :
    ∃ z : Z → ℝ, z ⬝ᵥ z ≤ 1 ∧ k ≤ z ⬝ᵥ v := by
  let t := √(v ⬝ᵥ v)
  have ht : k < t := Real.lt_sqrt_of_sq_lt hv
  have hp := hk.trans ht
  have hq : t^2 = v ⬝ᵥ v := Real.sq_sqrt (Angle.nn _)
  refine ⟨t⁻¹ • v,?_,?_⟩
  · rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← hq]
    exact le_of_eq (by field_simp)
  · rw [smul_dotProduct,smul_eq_mul,← hq]
    exact ht.le.trans_eq (by field_simp)

theorem bad_choice (hK : 2^256 ≤ K) {u : H → ℝ} (h : Bad K Q u) :
    ∃ (w : L → ℝ) (z : Z → ℝ), w ⬝ᵥ w ≤ 1 ∧ z ⬝ᵥ z ≤ 1 ∧
      1/(K:ℝ)^1200 ≤ value Q z u w := by
  have hp := pos (big hK)
  obtain ⟨w,hw,hq⟩ := h
  have hh : (1/(K:ℝ)^1200)^2 < test Q (tens u w) := by
    rw [div_pow,one_pow,← pow_mul]
    exact hq
  obtain ⟨z,hz,hs⟩ := large_witness (by positivity : 0 < 1/(K:ℝ)^1200)
    (Q *ᵥ tens u w) hh
  exact ⟨w,z,hw.le,hz,hs⟩

theorem Input.select (h : Input K e T v Q) (hK : 2^256 ≤ K) :
    ∃ (B : Finset Y) (x : Y → H → ℝ) (y : Y → L → ℝ) (z : Y → Z → ℝ),
      B ⊆ T ∧ B.Nonempty ∧ T.card * exp (-(K:ℝ)^6000) ≤ (B.card:ℝ) ∧
      (∀ i, x i ⬝ᵥ x i ≤ 1) ∧ (∀ i, y i ⬝ᵥ y i ≤ 1) ∧
      (∀ i ∈ B, x i = v i) ∧ (∀ i ∈ B, z i ⬝ᵥ z i ≤ 1) ∧
      (∀ i ∈ B, 1/(K:ℝ)^1200 ≤ value Q (z i) (x i) (y i)) := by
  let B := T.filter fun i => Bad K Q (v i)
  have hs : B ⊆ T := filter_subset _ _
  have hc : T.card * exp (-(K:ℝ)^6000) ≤ (B.card:ℝ) := by
    simpa only [B,← sum_filter,sum_const,nsmul_eq_mul,mul_one] using h.bad
  have hb : B.Nonempty := card_pos.mp (by
    exact_mod_cast lt_of_lt_of_le (mul_pos (card_real h.nonempty) (exp_pos _)) hc)
  have hx (i : Y) : ∃ (y : L → ℝ) (z : Z → ℝ), y ⬝ᵥ y ≤ 1 ∧ z ⬝ᵥ z ≤ 1 ∧
      (i ∈ B → 1/(K:ℝ)^1200 ≤ value Q z (v i) y) := by
    by_cases hi : i ∈ B
    · obtain ⟨y,z,hy,hz,hu⟩ := bad_choice hK (mem_filter.mp hi).2
      exact ⟨y,z,hy,hz,fun _ => hu⟩
    exact ⟨0,0,by simp,by simp,fun h' => (hi h').elim⟩
  choose y z hy hz hu using hx
  refine ⟨B,fun i => if i ∈ B then v i else 0,y,z,hs,hb,hc,?_,hy,?_,fun i _ => hz i,?_⟩
  · intro i
    dsimp only
    split
    · exact h.unit _ (hs ‹_›)
    simp
  · exact fun i hi => ite_eq_left hi
  exact fun i hi => by dsimp only; rw [ite_eq_left hi]; exact hu i hi

theorem Input.mean (h : Input K e T v Q) (hK : 2^256 ≤ K) (hu : U ⊆ T)
    (hn : U.Nonempty) (hc : T.card * exp (-(K:ℝ)^164000) ≤ (U.card:ℝ))
    (w : L → ℝ) (hw : w ⬝ᵥ w = 1) :
    avg U (fun i => test Q (tens (v i) w)) ≤ 5 / (K:ℝ)^4000 := by
  have hk := big hK
  have hp := pos hk
  let f (i : Y) := test Q (tens (v i) w)
  let g (i : Y) := if 4/(K:ℝ)^4000 < f i then (1:ℝ) else 0
  have h₁ : avg U g ≤ 1/(K:ℝ)^4000 := by
    rw [avg,div_le_iff₀ (card_real hn),mul_comm (1 / _)]
    apply (event_on hu (h.tail w hw)).trans
    have hd : exp (-(K:ℝ)^200000) ≤ exp (-(K:ℝ)^164000) * (1/(K:ℝ)^4000) :=
      (exp_reduce hk (by decide) (by decide : 10000 < 200000)).trans
        (mul_le_mul_of_nonneg_left (exp_small hk (by decide)) (exp_pos _).le)
    exact (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg T.card)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hc (by positivity))
  have h₂ (i : Y) (hi : i ∈ U) : f i ≤ 4/(K:ℝ)^4000 + g i := by
    have hb : f i ≤ 1 := (h.short _).trans <| by
      rw [tens_sq,hw,mul_one]; exact h.unit i (hu hi)
    unfold g
    split
    · exact hb.trans (le_add_of_nonneg_left (by positivity))
    exact (le_of_not_gt ‹_›).trans_eq (add_zero _).symm
  have ha := avg_mono h₂
  rw [avg_add,avg_const hn] at ha
  exact ha.trans ((add_le_add le_rfl h₁).trans_eq (by ring))

end LogRank.PaneFlow
