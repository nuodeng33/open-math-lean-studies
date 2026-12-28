module

public import LogRank.CoordinateMinors

/-! A large margin on every choice of signs would place a cube
in the projected convex hull. Here only the comparison with
linear functionals is used. No topological closure is needed. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Charts

open Finset Matrix Saddle
variable {X Y Z I J : Type} {r n m k d : ℕ} {F : Matrix X Y ℝ} {a : X → Vec r}

variable [Fintype I] [DecidableEq I]
    {t : ℝ} {e : I ↪ Fin r} {u : I → ℝ}

def Realize (a : X → Vec r) (e : I ↪ Fin r) (u : I → ℝ) (t : ℝ) :=
  ∀ b : I → Bool, ∃ x, ∀ i, if b i then u i + t ≤ a x (e i) else a x (e i) ≤ u i - t

omit [DecidableEq I] in
theorem linear_sum (L : (I → ℝ) →ₗ[ℝ] ℝ) :
    ∃ c : I → ℝ, ∀ v, L v = ∑ i, c i * v i := by
  let D (i j : I) : ℝ := by classical exact if i=j then 1 else 0
  refine ⟨fun i => L (D i),fun v => ?_⟩
  have he : v = ∑ i, v i • D i := by
    classical
    ext j
    simp [Finset.sum_apply,D]
  conv => lhs; rw [he]
  rw [map_sum]
  exact sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]

omit [DecidableEq I] in
theorem Realize.extreme (h : Realize a e u t) (v : I → ℝ) (hv : ∀ i, |v i| ≤ t)
    (L : (I → ℝ) →ₗ[ℝ] ℝ) :
    ∃ x, L v + L u ≤ L (fun i => a x (e i)) := by
  obtain ⟨c,hc⟩ := linear_sum L
  obtain ⟨x,hx⟩ := h (fun i => decide (0 ≤ c i))
  refine ⟨x,?_⟩
  rw [← map_add,hc,hc]
  refine sum_le_sum fun i _ => ?_
  have hh := hx i
  have hu := abs_le.mp (hv i)
  change c i * (v i + u i) ≤ _
  by_cases hi : 0 ≤ c i
  · simp only [decide_eq_true hi,↓reduceIte] at hh
    exact mul_le_mul_of_nonneg_left (by linarith) hi
  simp only [decide_eq_false hi,Bool.false_eq_true,↓reduceIte] at hh
  exact mul_le_mul_of_nonpos_left (by linarith) (le_of_not_ge hi)

omit [DecidableEq I] in
theorem Realize.dominate (h : Realize a e u t) (v : I → ℝ) (hv : ∀ i, |v i| ≤ t)
    (L : (I → ℝ) →ₗ[ℝ] ℝ) :
    ∃ x, |L v| ≤ |L (fun i => a x (e i))| := by
  have hh (M : (I → ℝ) →ₗ[ℝ] ℝ) : ∃ x, M v ≤ |M (fun i => a x (e i))| := by
    obtain ⟨x,hx⟩ := h.extreme v hv M
    obtain ⟨y,hy⟩ := h.extreme (-v) (fun i => by simpa using hv i) (-M)
    simp only [LinearMap.neg_apply,map_neg,neg_neg] at hy
    by_cases hu : 0 ≤ M u
    · exact ⟨x,(by linarith : M v ≤ M (fun i => a x (e i))).trans (le_abs_self _)⟩
    exact ⟨y,(by linarith : M v ≤ -M (fun i => a y (e i))).trans (neg_le_abs _)⟩
  rcases le_total 0 (L v) with h₀|h₀
  · rw [abs_of_nonneg h₀]
    exact hh L
  rw [abs_of_nonpos h₀]
  simpa using hh (-L)

theorem Realize.compare (h : Realize a e u t) (S : Finset I)
    (M : Matrix I I ℝ) (hv : ∀ i ∈ S, ∀ j, |M i j| ≤ t) :
    ∃ N : Matrix I I ℝ, |M.det| ≤ |N.det| ∧
      (∀ i ∈ S, ∃ x, ∀ j, N i j = a x (e j)) ∧ (∀ i ∉ S, N i = M i) := by
  induction S using Finset.induction_on generalizing M with
  | empty => exact ⟨M,le_rfl,by simp⟩
  | @insert i S hi ih =>
    let D := (LinearMap.proj i : (I → ℝ) →ₗ[ℝ] ℝ).comp Mᵀ.cramer
    obtain ⟨x,hx⟩ := h.dominate (M i) (hv i (mem_insert_self i _)) D
    simp only [D,LinearMap.comp_apply,LinearMap.proj_apply,cramer_transpose_apply,
      updateRow_eq_self] at hx
    let B := M.updateRow i (fun j => a x (e j))
    have hh (l) (hl : l ∈ S) (j) : |B l j| ≤ t := by
      have hn : l ≠ i := fun he => hi (he ▸ hl)
      rw [show B l j = M l j from by simp [B,Matrix.updateRow_apply,hn]]
      exact hv l (mem_insert_of_mem hl) j
    obtain ⟨N,hn,he,hf⟩ := ih B hh
    refine ⟨N,hx.trans hn,fun l hl => ?_,fun l hl => ?_⟩
    · rcases mem_insert.mp hl with rfl|hl
      · exact ⟨x,fun j => by rw [hf _ hi]; simp [B,Matrix.updateRow_apply]⟩
      exact he l hl
    simp only [mem_insert,not_or] at hl
    rw [hf _ hl.2]
    ext j
    simp [B,Matrix.updateRow_apply,hl.1]

theorem Bounded.cube (hb : Bounded a) (h : Realize a e u t)
    (M : Matrix I I ℝ) (hv : ∀ i j, |M i j| ≤ t) : |M.det| ≤ 1 := by
  obtain ⟨N,hm,hh,_⟩ := h.compare univ M (fun i _ => hv i)
  choose l hl using fun i => hh i (mem_univ _)
  rw [show N = Matrix.of (fun i j => a (l i) (e j)) from Matrix.ext hl] at hm
  exact hm.trans (hb I l e)

end LogRank.Charts
