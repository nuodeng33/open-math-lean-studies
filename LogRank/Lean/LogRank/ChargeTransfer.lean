module

public import LogRank.NormalizeLikelihood

/-! Simultaneous transfer of the information bound and of the
weighted squared error through arbitrary local maps. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Signal

open Finset LogRank.Positive
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    [Nonempty X] [Nonempty Y] [Nonempty I] [Nonempty J]
    {p u : X → ℝ} {q v : Y → ℝ} {a : I → ℝ} {c : J → ℝ}
    {l : I → X} {r : J → Y} {f : X → Y → Bool} {b : Bool} {H L R : ℕ}

theorem Pays.transfer {Z : X → Y → ℝ} {C : ℝ} (hz : Pays p q Z C)
    (tx : Lifted l a p) (ty : Lifted r c q) :
    Pays a c (fun i j => Z (l i) (r j)) (4*C) := by
  induction hz with
  | offset A B =>
    rw [mul_zero]
    exact .offset (A ∘ l) (B ∘ r)
  | @term u v t hu hv ht =>
    obtain ⟨m,w,hm,hm',hw,he,hc⟩ := tx.transfer hu
    obtain ⟨n,z,hn,hn',hz,hg,hd⟩ := ty.transfer hv
    have hb : (fun i j => (t • atom p q u v) (l i) (r j)) =
        (t*m*n) • atom a c w z := by
      funext i j
      simp only [atom,pair,Pi.smul_apply,smul_eq_mul,Pi.div_apply,he,hg]
      ring
    rw [hb]
    apply (Pays.term hw hz (show 0 ≤ t*m*n by positivity)).mono
    have h₁ := (mul_le_mul_of_nonneg_left hc hn).trans
      (mul_le_mul_of_nonneg_right hn' (mul_nonneg (by norm_num)
        (hu.relative_nonneg tx.full tx.target)))
    have h₂ := (mul_le_mul_of_nonneg_left hd hm).trans
      (mul_le_mul_of_nonneg_right hm' (mul_nonneg (by norm_num)
        (hv.relative_nonneg ty.full ty.target)))
    linarith only [mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) ht]
  | add _ _ h k =>
    rw [mul_add]
    exact h.add k
  | mono _ he h => exact h.mono (mul_le_mul_of_nonneg_left he (by norm_num))

omit [Nonempty X] [Nonempty Y] [Nonempty I] [Nonempty J] in
theorem Lifted.expect (tx : Lifted l a p) (ty : Lifted r c q)
    (W : X → Y → ℝ) (hw : ∀ x y, 0 ≤ W x y) :
    expectation (fun i j => W (l i) (r j)) a c ≤ 4*expectation W p q := by
  rw [expectation_field,expectation_field]
  have hh i : field (fun i j => W (l i) (r j)) c i ≤ 2 * field W q (l i) :=
    ty.control (W (l i)) (hw _)
  have hc : ∀ x, 0 ≤ field W q x := fun x => mean_nonneg ty.full (hw x)
  apply (mean_mono tx.small hh).trans
  change mean a (fun i => 2*((field W q) ∘ l) i) ≤ 4 * mean p (field W q)
  rw [mean_scale]
  linarith only [tx.control (field W q) hc]

end LogRank.Signal
