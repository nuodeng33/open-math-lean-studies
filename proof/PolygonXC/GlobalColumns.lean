module

public import PolygonXC.GlobalRows
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# From two lower chains to all affine inequalities

The sign of the coefficient of the ordinate determines which chain to use. For vertical
supports the two horizontal distances to the extreme abscissas and a constant suffice.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace PolygonXC

variable {I : Type} {r s : ℕ}

/-- Nonnegative combination of the columns of a matrix. -/
def Represented (U : I → Fin r → ℝ) (f : I → ℝ) : Prop :=
  ∃ c : Fin r → ℝ, (∀ k, 0 ≤ c k) ∧ ∀ i, f i = ∑ k, U i k * c k

private lemma append_nonneg {u : Fin r → ℝ} {v : Fin s → ℝ}
    (hu : ∀ k, 0 ≤ u k) (hv : ∀ k, 0 ≤ v k) : ∀ k, 0 ≤ Fin.append u v k := by
  intro k
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · rw [Fin.append_left]
    exact hu i
  · rw [Fin.append_right]
    exact hv j

private lemma represented_append (U : I → Fin r → ℝ) (V : I → Fin s → ℝ)
    (f : I → ℝ) (h : Represented U f ∨ Represented V f) :
    Represented (fun i ↦ Fin.append (U i) (V i)) f := by
  rcases h with ⟨c, hc, hrep⟩ | ⟨c, hc, hrep⟩
  · refine ⟨Fin.append c 0, append_nonneg hc (fun _ ↦ le_rfl), fun i ↦ ?_⟩
    simpa [Fin.sum_univ_add] using hrep i
  · refine ⟨Fin.append 0 c, append_nonneg (fun _ ↦ le_rfl) hc, fun i ↦ ?_⟩
    simpa [Fin.sum_univ_add] using hrep i

private lemma scaled_lower {x y : I → ℝ} {U : I → Fin r → ℝ}
    (h : ∀ l : Lines x y, Represented U (fun i ↦ lowerSlack x y i l))
    {a b c : ℝ} (hb : 0 < b) {f : I → ℝ} (hf : ∀ i, 0 ≤ f i)
    (heq : ∀ i, f i = a * x i + b * y i + c) : Represented U f := by
  let l : ℝ × ℝ := (-a / b, c / b)
  have hscale : ∀ i, f i = b * lineVal x y i l := by
    intro i
    rw [heq]
    simp only [lineVal, l]
    field_simp
    ring
  have hline : ∀ i, 0 ≤ lineVal x y i l :=
    fun i ↦ nonneg_of_mul_nonneg_right (by rw [← hscale]; exact hf i) hb
  obtain ⟨w, hw, hrep⟩ := h ⟨l, hline⟩
  refine ⟨fun k ↦ w k * b, fun k ↦ mul_nonneg (hw k) hb.le, fun i ↦ ?_⟩
  have hw' : lineVal x y i l = ∑ k, U i k * w k := hrep i
  rw [hscale, hw', mul_comm, Finset.sum_mul]
  simp only [mul_assoc]

private lemma vertical_width {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    ∃ V : Fin n → Fin 3 → ℝ, (∀ i k, 0 ≤ V i k) ∧
      ∀ a c : ℝ, (∀ i, 0 ≤ a * x i + c) → Represented V (fun i ↦ a * x i + c) := by
  have hn' : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨l, _, hl⟩ := Finset.univ.exists_min_image x hn'
  obtain ⟨u, _, hu⟩ := Finset.univ.exists_max_image x hn'
  refine ⟨fun i ↦ ![x i - x l, x u - x i, 1], ?_, ?_⟩
  · intro i k
    fin_cases k
    · exact sub_nonneg.mpr (hl i (Finset.mem_univ i))
    · exact sub_nonneg.mpr (hu i (Finset.mem_univ i))
    · exact zero_le_one
  · intro a c hf
    rcases le_total 0 a with ha | ha
    · refine ⟨![a, 0, a * x l + c], ?_, fun i ↦ ?_⟩
      · intro k
        fin_cases k
        · exact ha
        · exact le_rfl
        · exact hf l
      · simp [Fin.sum_univ_three]
        ring
    · refine ⟨![0, -a, a * x u + c], ?_, fun i ↦ ?_⟩
      · intro k
        fin_cases k
        · exact le_rfl
        · exact neg_nonneg.mpr ha
        · exact hf u
      · simp [Fin.sum_univ_three]
        ring

/-- A common nonnegative factor for all affine functions nonnegative on the input. -/
theorem affineWidth_of_chainBound {C : ℝ} (hC : 0 < C) (h : ChainBound C)
    {n : ℕ} (hn : 0 < n) (x y : Fin n → ℝ) :
    ∃ (r : ℕ) (U : Fin n → Fin r → ℝ), (r : ℝ) ≤ 2 * C * Real.sqrt n + 5 ∧
      (∀ i k, 0 ≤ U i k) ∧
      ∀ a b c : ℝ, (∀ i, 0 ≤ a * x i + b * y i + c) →
        Represented U (fun i ↦ a * x i + b * y i + c) := by
  obtain ⟨r, hr, U, hu, hU⟩ := lowerWidth_of_chainBound hC h x y
  obtain ⟨s, hs, V, hv, hV⟩ := lowerWidth_of_chainBound hC h x (fun i ↦ -y i)
  obtain ⟨W, hw, hW⟩ := vertical_width hn x
  refine ⟨(r + 1 + (s + 1)) + 3, fun i ↦ Fin.append (Fin.append (U i) (V i)) (W i),
    ?_, fun i ↦ append_nonneg (append_nonneg (hu i) (hv i)) (hw i), ?_⟩
  · push_cast
    linarith
  · intro a b c hf
    apply represented_append
    rcases lt_trichotomy 0 b with hb | hb | hb
    · left
      apply represented_append
      exact .inl (scaled_lower (x := x) (y := y) (a := a) (c := c) hU hb hf (fun _ ↦ rfl))
    · right
      subst b
      simp only [zero_mul, add_zero] at hf ⊢
      exact hW a c hf
    · left
      apply represented_append
      exact .inr (scaled_lower (x := x) (y := fun i ↦ -y i) (a := a) (c := c) hV
        (neg_pos.mpr hb) hf (fun i ↦ by simp))

end PolygonXC
