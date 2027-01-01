module

public import LogRank.CanopyEasyLinear
public import LogRank.CanopyEasyPull

/-! A large protocol lower bound forces a dispersed selection on a genuine subtable. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.CanopyEasy

open Finset Real Matrix Compression Moment LogRankConjecture
open scoped Classical
variable {H X Y : Type} [Fintype H] [Fintype X] [Fintype Y]
    {f : X → Y → Bool} {U V : Finset X} {T W : Finset Y}
    {x : X → H → ℝ} {y : Y → H → ℝ} {r n u : ℕ} {c L : ℝ}

variable {a b : ℕ} {M G : ℝ}

/-- Repeated inputs are unnecessary. Both embeddings are injective. -/
theorem force (hf : (commMatrix f).rank ≤ r) (hM : 0 < M)
    (hr : log ((r:ℝ)+1) ≤ L) (ha : M*L ≤ a)
    (hb : 0 < b) (hp : G ≤ (b:ℝ)^2)
    (hc : SignTest.total b a r < detCommComplexity f) :
    ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (_ : Nonempty I) (_ : Nonempty J)
      (l : I ↪ X) (p : J ↪ Y) (U : Finset I) (T : Finset J)
      (d : ℕ) (c : ℝ) (x : I → Fin d → ℝ) (y : J → Fin d → ℝ),
      let g := fun i j => f (l i) (p j)
      (commMatrix g).rank ≤ r ∧ Canopy.Selection M g U T c x y ∧
      d ≤ r+1 ∧ (√((r:ℝ)+1))⁻¹ ≤ c ∧
      Canopy.loss U T ≤ M * log ((r:ℝ)+1) / 2 ∧ G*c^2 < 1 := by
  obtain ⟨I,J,_,_,_,_,l,p,ht,U,T,d,c,x,y,hs⟩ :=
    (margin_dichotomy hf hM hr ha hb hp).resolve_left hc.not_ge
  exact ⟨I,J,inferInstance,inferInstance,inferInstance,inferInstance,
    l,p,U,T,d,c,x,y,ht,hs⟩

omit [Fintype X] in
theorem fit_protocol (h : Canopy.Fit f U T c x y) (hf : (commMatrix f).rank ≤ r)
    (hb : c⁻¹ ≤ (b:ℝ)) :
    detCommComplexity (block f U T) ≤ SignTest.total b 0 r := by
  have hc := h.pos
  have hb' : 0 < b := Nat.cast_pos (α := ℝ) |>.mp ((by positivity : 0 < c⁻¹).trans_le hb)
  have h₁ : (commMatrix (block f U T)).rank ≤ r :=
    (Matrix.rank_submatrix_le (commMatrix f) (fun i : U => i.val)
      (fun j : T => j.val)).trans hf
  have hsize : (bitMatrix (block f U T)).rank ≤ 2^(height r)+1 := by
    rw [matrix_eq] at h₁
    exact h₁.trans ((lt_two_height r).le.trans (Nat.le_succ _))
  exact (SignTest.class_levels hb' 0 (height r) _ _ _ (margin h hb).available hsize).cost_le

end LogRank.CanopyEasy
