module

public import RankCompetition.NR01.TransferCubePaired

/-! The two and three point starting matrices have trivial
nullspace. Every distance between different base angles is
strictly positive. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Module Real
open scoped Classical Matrix

namespace RankCompetition.NR01.Transfer

variable {n m : ℕ}

lemma free_two {M : Fin 2 → Fin 2 → ℝ} (hd : ∀ i, M i i = 0)
    (hp : ∀ i j, i ≠ j → 0 < M i j) : KernelFree M := by
  intro x hx
  have h₀ : M 0 1*x 1 = 0 := by simpa [Fin.sum_univ_succ,hd] using hx 0
  have h₁ : M 1 0*x 0 = 0 := by simpa [Fin.sum_univ_succ,hd] using hx 1
  ext i
  fin_cases i
  · exact (mul_eq_zero.mp h₁).resolve_left (hp _ _ (by decide)).ne'
  exact (mul_eq_zero.mp h₀).resolve_left (hp _ _ (by decide)).ne'

lemma free_three {M : Fin 3 → Fin 3 → ℝ} (hd : ∀ i, M i i = 0)
    (hs : ∀ i j, M i j = M j i) (hp : ∀ i j, i ≠ j → 0 < M i j) : KernelFree M := by
  intro x hx
  have he (i) : M i 0*x 0 + M i 1*x 1 + M i 2*x 2 = 0 := by
    simpa [Fin.sum_univ_succ,add_assoc] using hx i
  have h₀ := he 0
  have h₁ := he 1
  have h₂ := he 2
  rw [hd] at h₀
  rw [hd,hs 1 0] at h₁
  rw [hd,hs 2 0,hs 2 1] at h₂
  have hp₁ := (hp 0 1 (by decide)).ne'
  have hp₂ := (hp 0 2 (by decide)).ne'
  have hz : x 0 = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) hp₁) hp₂)
    rw [mul_zero]
    linear_combination M 0 2*h₁ + M 0 1*h₂ - M 1 2*h₀
  have ha : x 1 = 0 := (mul_eq_zero.mp
    (show M 1 2*x 1 = 0 by simpa [hz] using h₂)).resolve_left (hp _ _ (by decide)).ne'
  have hb : x 2 = 0 := (mul_eq_zero.mp
    (show M 1 2*x 2 = 0 by simpa [hz] using h₁)).resolve_left (hp _ _ (by decide)).ne'
  ext i
  fin_cases i <;> assumption

lemma line_free (h : m = 2 ∨ m = 3) (hn : m ≤ n) :
    KernelFree (lineDistance n (fun i : Fin m => i.val)).row := by
  let M := lineDistance n (fun i : Fin m => i.val)
  let e := Fin.castLEEmb hn
  have he (i j) : M.row i j = distance n (e i) (e j) := by
    change 1 - cos ((2*(i.val:ℝ)-2*j.val)*theta n) =
      1 - cos (2*(i.val:ℝ)*theta n-2*j.val*theta n)
    rw [sub_mul]
  have hd (i) : M.row i i = 0 := (he i i).trans (distance_diag _)
  have hs (i j) : M.row i j = M.row j i := by
    rw [he,he]
    exact congrArg (fun A : Matrix (Fin n) (Fin n) ℝ => A (e j) (e i)) (distance_symmetric n)
  have hp (i j) (hij : i ≠ j) : 0 < M.row i j := by
    rw [he]
    exact distance_positive _ _ (e.injective.ne hij)
  change KernelFree M.row
  rcases h with rfl|rfl
  · exact free_two hd hp
  exact free_three hd hs hp

end RankCompetition.NR01.Transfer
