module

public import LogRank.FoldFitLens

/-! Exact pairing, evaluation, grade and empty-word conditions for the physical minimum. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Fold

open Matrix Jet Compression Grade Square Rounds
open scoped Classical

variable {X Z V : Type} [Fintype Z] [Fintype V] {d n G W : ℕ}
    {w : Z → ℕ} {u : V → ℕ} {a : ℕ → ℝ} {c : ℝ} {f : Key Z d → ℝ}

theorem fit_pairing (hd : d ≤ n) (e : Z ↪ V) (hw : ∀ i, u (e i) = w i)
    (G : ℕ) (a : ℕ → ℝ) (c D : ℝ) (z : X → V → ℝ) (x : X) (f : Key Z d → ℝ) :
    let v := fit G (fun l => a l * (c*D)) u z x e (source n w a c f)
    size v = (damp V d c *ᵥ inject d e *ᵥ f) ⬝ᵥ truncate hd (attenuate (a ∘ u) (ray v)) := by
  intro v
  rw [fit_dot G (fun l => a l * (c*D)) u z x e (source n w a c f)]
  rw [← source_inject n e hw]
  exact pairing_lift hd _ _ _

theorem fit_eval (hd : d ≤ n) (e : Z ↪ V) (hw : ∀ i, u (e i) = w i)
    (G : ℕ) (ha : ∀ i, 1 ≤ a i) (hc : 1 ≤ c) (D : ℝ)
    (z : X → V → ℝ) (x i : X) (f : Key Z d → ℝ) :
    let v := fit G (fun l => a l * (c*D)) u z x e (source n w a c f)
    let q := lens a u (c • (D • z))
    Jet.eval (q i - q x) ⬝ᵥ v = Jet.eval ((D • z) i - (D • z) x) ⬝ᵥ (inject d e *ᵥ f) := by
  intro v q
  unfold v q fit
  rw [lens_scale,E₀_eval,← source_inject n e hw]
  exact source_eval hd ha hc u (D • z) x i _

omit [Fintype V] in
theorem inject_low (e : Z ↪ V) (hw : ∀ i, u (e i) = w i) (hf : Low w G f) :
    Low u G (inject d e *ᵥ f) := by
  intro b hb
  by_cases h : b ∈ Set.range (along d e)
  · obtain ⟨l,rfl⟩ := h
    rw [inject_mulVec]
    exact hf _ (hb.trans_eq (along_wt e hw l))
  exact inject_zero _ _ _ h

theorem fit_low (n : ℕ) (e : Z ↪ V) (hw : ∀ i, u (e i) = w i)
    (hG : G ≤ W) (a : ℕ → ℝ) (c D : ℝ) (z : X → V → ℝ) (x : X) (hf : Low w G f) :
    Low u W (fit W (fun l => a l * (c*D)) u z x e (source n w a c f)) := by
  apply E₀_low
  apply inject_low e hw
  exact source_low n a c (fun b hb => hf b (hG.trans_lt hb))

theorem fit_empty (n G : ℕ) (e : Z ↪ V) (w : Z → ℕ) (u : V → ℕ)
    (a : ℕ → ℝ) (c D : ℝ) (z : X → V → ℝ) (x : X) (f : Key Z d → ℝ) :
    fit G (fun l => a l * (c*D)) u z x e (source n w a c f) (empty V n) =
      f (empty Z d) := by
  rw [fit,E₀_empty,← along_empty n e,inject_mulVec,source_empty]

theorem fit_zero (n G : ℕ) (e : Z ↪ V) (w : Z → ℕ) (u : V → ℕ)
    (a : ℕ → ℝ) (c D : ℝ) (z : X → V → ℝ) (x : X) (hf : f (empty Z d) = 0) :
    fit G (fun l => a l * (c*D)) u z x e (source n w a c f) (empty V n) = 0 :=
  (fit_empty n G e w u a c D z x f).trans hf

omit [Fintype V] in
theorem inject_empty (e : Z ↪ V) (f : Key Z d → ℝ) :
    (inject d e *ᵥ f) (empty V d) = f (empty Z d) := by
  rw [← along_empty d e,inject_mulVec]

theorem source_size_le (hd : d ≤ n) (ha : ∀ i, 1 ≤ a i) (hc : 1 ≤ c)
    (w : Z → ℕ) (hf : en f ≤ 1) : size (source n w a c f) ≤ 1 :=
  size_le zero_le_one (by rw [one_pow]; exact source_le hd ha hc w hf)

theorem ray_empty (hf : f (empty Z d) = 0) : ray f (empty Z d) = 0 := by
  rw [ray,Pi.smul_apply,hf,smul_zero]

theorem ray_low (hf : Low w G f) : Low w G (ray f) := by
  intro b hb
  rw [ray,Pi.smul_apply,hf b hb,smul_zero]

end LogRank.Fold
