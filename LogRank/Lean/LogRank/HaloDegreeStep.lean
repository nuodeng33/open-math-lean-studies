module

public import LogRank.HaloDegreeBase

/-! Multiplying by two equal sign columns preserves a vector and raises its degree by two. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Halo

open Matrix
variable {X Y I : Type} {d : ℕ} {f : X → Y → Bool} {a b : X → ℝ}

theorem mul_span {v : I → X → ℝ} {U : Submodule ℝ (X → ℝ)}
    (hb : b ∈ Submodule.span ℝ (Set.range v)) (h : ∀ i, a * v i ∈ U) : a * b ∈ U := by
  induction hb using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨i, rfl⟩ := hw
    exact h i
  | zero =>
    rw [mul_zero]
    exact U.zero_mem
  | add u v _ _ hu hv =>
    rw [mul_add]
    exact U.add_mem hu hv
  | smul c u _ hu =>
    rw [mul_smul_comm]
    exact U.smul_mem c hu

theorem degree_zero (f : X → Y → Bool) : (1 : X → ℝ) ∈ degree f 0 := by
  apply Submodule.subset_span
  refine ⟨Fin.elim0, ?_⟩
  ext i
  simp

theorem degree_step (ha : a ∈ degree f d) (y : Y) :
    a * (fun i => Paths.signed f i y) ∈ degree f (d + 1) := by
  rw [mul_comm]
  apply mul_span ha
  intro w
  apply Submodule.subset_span
  refine ⟨Fin.cons y w, ?_⟩
  ext i
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Pi.mul_apply]

theorem degree_extend (ha : a ∈ degree f d)
    (hb : b ∈ Submodule.span ℝ (Set.range (fun y : Y => fun i => Paths.signed f i y))) :
    a * b ∈ degree f (d + 1) :=
  mul_span hb (degree_step ha)

theorem degree_raise [Nonempty Y] (ha : a ∈ degree f d) : a ∈ degree f (d + 2) := by
  obtain ⟨y⟩ := ‹Nonempty Y›
  have h := degree_step (degree_step ha y) y
  have he : (fun i => Paths.signed f i y) * (fun i => Paths.signed f i y) = (1 : X → ℝ) := by
    ext i
    rw [Pi.mul_apply, ← sq, Angle.sign_square, Pi.one_apply]
  rwa [mul_assoc, he, mul_one] at h

theorem shells_col [Nonempty Y] {Z : Matrix X X ℝ}
    (hz : ∀ j, Z.col j ∈ Submodule.span ℝ (Set.range (fun y : Y => fun i => Paths.signed f i y)))
    (d : ℕ) (j : X) :
    (shells Z (full X) d).1.col j ∈ degree f d ∧
    (shells Z (full X) d).2.col j ∈ degree f (d - 1) := by
  induction d with
  | zero => exact ⟨degree_zero f, (degree f 0).zero_mem⟩
  | succ d ih =>
    let A := (shells Z (full X) d).1.col j
    let B := (shells Z (full X) d).2.col j
    change A * Z.col j + B * 1 ∈ degree f (d + 1) ∧
      A * 1 + B * Z.col j ∈ degree f d
    rw [mul_one, mul_one]
    constructor
    · refine Submodule.add_mem _ (degree_extend ih.1 (hz j)) ?_
      cases d with
      | zero => exact (degree f 1).zero_mem
      | succ d => exact degree_raise ih.2
    · refine Submodule.add_mem _ ih.1 ?_
      cases d with
      | zero =>
        change (0 : X → ℝ) * Z.col j ∈ degree f 0
        rw [zero_mul]
        exact (degree f 0).zero_mem
      | succ d => exact degree_extend ih.2 (hz j)

end LogRank.Halo
