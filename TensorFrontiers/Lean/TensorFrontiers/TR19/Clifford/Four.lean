module

public import TensorFrontiers.TR19.Clifford.Halve
public import StructureCompetition.BinaryMode.Saturation
public import Mathlib.Tactic.FinCases

/-! One and two generators force even and quaternionic dimension, respectively. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open StructureCompetition.BinaryMode Module
open scoped RealInnerProductSpace Classical

namespace TensorFrontiers.TR19.Clifford

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]


variable {A B : Op E} {V : Submodule ℝ E} {s : ℕ}

theorem even_rank [FiniteDimensional ℝ E] (ha : Stable V A) (h : A * A = -1) :
    2 ∣ finrank ℝ V := by
  rcases Nat.even_or_odd (finrank ℝ V) with he|ho
  · exact even_iff_two_dvd.mp he
  let T : Op V := A.restrict ha
  have ht : T * T = (-1 : ℝ) • (1 : Op V) := by
    ext x : 1
    apply Subtype.ext
    change (A * A) x = (-1 : ℝ) • (x : E)
    rw [h,neg_one_smul]
    rfl
  have he := congrArg LinearMap.det ht
  rw [map_mul,LinearMap.det_smul,ho.neg_one_pow,map_one] at he
  nlinarith only [he,sq_nonneg (LinearMap.det T)]

theorem System.twice (G : System s E) {i : ℕ} (hi : i < s) (x : E) :
    G.J i (G.J i x) = -x := by
  change (G.J i * G.J i) x = _
  rw [G.negSq i hi]
  rfl

theorem System.iso (G : System s E) {i : ℕ} (hi : i < s) (x y : E) :
    ⟪G.J i x,G.J i y⟫ = ⟪x,y⟫ := by
  rw [G.skew i hi, G.twice hi, inner_neg_right, neg_neg]

theorem System.alt (G : System s E) {i : ℕ} (hi : i < s) (x : E) : ⟪G.J i x,x⟫ = 0 := by
  have h := G.skew i hi x x
  rw [real_inner_comm (G.J i x) x] at h
  linarith only [h]

theorem System.pair (G : System s E) {i j : ℕ} (hi : i < s) (hj : j < s) (hne : i ≠ j)
    (x : E) : ⟪G.J i x,G.J j x⟫ = 0 := by
  have h := G.skew i hi x (G.J j x)
  rw [(G.anti i j hi hj hne).apply,inner_neg_right,neg_neg] at h
  have h' := G.skew j hj x (G.J i x)
  rw [real_inner_comm (G.J i x) (G.J j x)] at h'
  linarith only [h,h']

def four (A B : Op E) (x : E) : Fin 4 → E := ![x,A x,B x,A (B x)]

theorem four_orthonormal (G : System s E) {i j : ℕ} (hi : i < s) (hj : j < s)
    (hne : i ≠ j) {x : E} (hx : ‖x‖ = 1) :
    Orthonormal ℝ (four (G.J i) (G.J j) x) := by
  have normJ {l : ℕ} (hl : l < s) (y : E) : ‖G.J l y‖ = ‖y‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq, G.iso hl, real_inner_self_eq_norm_sq]
  have a := G.alt hi x
  have b := G.alt hj x
  have c := G.pair hi hj hne x
  have e := G.alt hi (G.J j x)
  have f : ⟪x,G.J i (G.J j x)⟫ = 0 := by
    rw [G.skew i hi] at c
    exact neg_eq_zero.mp c
  have a' := a
  have b' := b
  have c' := c
  have e' := e
  have f' := f
  rw [real_inner_comm] at a' b' c' e' f'
  rw [orthonormal_iff_ite]
  intro u v
  fin_cases u <;> fin_cases v <;>
    simp [four, G.iso hi, normJ hi, normJ hj, hx, a, b, c, e, f, a', b', c', e', f']

theorem stable_span {ι : Type*} (v : ι → E) (h : ∀ i, A (v i) ∈ Submodule.span ℝ (Set.range v)) :
    Stable (Submodule.span ℝ (Set.range v)) A := by
  change Submodule.span ℝ (Set.range v) ≤ (Submodule.span ℝ (Set.range v)).comap A
  exact Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact h i)

theorem stable_four (G : System s E) {i j : ℕ} (hi : i < s) (hj : j < s)
    (hne : i ≠ j) (x : E) :
    Stable (Submodule.span ℝ (Set.range (four (G.J i) (G.J j) x))) (G.J i) ∧
      Stable (Submodule.span ℝ (Set.range (four (G.J i) (G.J j) x))) (G.J j) := by
  let W := Submodule.span ℝ (Set.range (four (G.J i) (G.J j) x))
  have h (a : Fin 4) : four (G.J i) (G.J j) x a ∈ W :=
    Submodule.subset_span ⟨a,rfl⟩
  have h0 : x ∈ W := h 0
  have h1 : G.J i x ∈ W := h 1
  have h2 : G.J j x ∈ W := h 2
  have h3 : G.J i (G.J j x) ∈ W := h 3
  have hs := (G.anti j i hj hi hne.symm).apply
  constructor
  · apply stable_span
    intro a
    fin_cases a
    · exact h1
    · change G.J i (G.J i x) ∈ W
      rw [G.twice hi]
      exact W.neg_mem h0
    · exact h3
    · change G.J i (G.J i (G.J j x)) ∈ W
      rw [G.twice hi]
      exact W.neg_mem h2
  apply stable_span
  intro a
  fin_cases a
  · exact h2
  · change G.J j (G.J i x) ∈ W
    rw [hs]
    exact W.neg_mem h3
  · change G.J j (G.J j x) ∈ W
    rw [G.twice hj]
    exact W.neg_mem h0
  · change G.J j (G.J i (G.J j x)) ∈ W
    rw [hs,G.twice hj,map_neg,neg_neg]
    exact h1

theorem quaternion_rank [FiniteDimensional ℝ E] {V : Submodule ℝ E} (G : System s E) {i j : ℕ}
    (hi : i < s) (hj : j < s) (hne : i ≠ j) (hA : Stable V (G.J i))
    (hB : Stable V (G.J j)) : 4 ∣ finrank ℝ V := by
  by_cases hz : V = ⊥
  · rw [Submodule.finrank_eq_zero.mpr hz]
    exact dvd_zero _
  obtain ⟨x,hx,hn⟩ := V.ne_bot_iff.mp hz
  let u := ‖x‖⁻¹ • x
  have hu : u ∈ V := V.smul_mem _ hx
  let W := Submodule.span ℝ (Set.range (four (G.J i) (G.J j) u))
  have hW : W ≤ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨l,rfl⟩
    fin_cases l
    · exact hu
    · exact hA _ hu
    · exact hB _ hu
    · exact hA _ (hB _ hu)
  have hw : finrank ℝ W = 4 := by
    simpa using finrank_span_eq_card (four_orthonormal G hi hj hne (normalized hn)).linearIndependent
  have he := Submodule.finrank_add_inf_finrank_orthogonal hW
  obtain ⟨h1,h2⟩ := stable_four G hi hj hne u
  have hrest : 4 ∣ finrank ℝ (Wᗮ ⊓ V : Submodule ℝ E) :=
    quaternion_rank (V := Wᗮ ⊓ V) G hi hj hne ((h1.orth (G.skew _ hi)).inf hA) ((h2.orth (G.skew _ hj)).inf hB)
  rw [← he,hw]
  exact dvd_add dvd_rfl hrest
termination_by finrank ℝ V
decreasing_by
  change finrank ℝ (Wᗮ ⊓ V : Submodule ℝ E) < _
  omega

end TensorFrontiers.TR19.Clifford
