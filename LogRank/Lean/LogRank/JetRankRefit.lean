module

public import LogRank.JetRankTrim

/-! A low-rank choice of all fitted columns with no increase of degree or squared length. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jet

open Finset Matrix Moment
variable {Z : Type} {d : ℕ}

variable {X Y : Type} [Fintype X]

theorem listRank_anchored (M : Matrix X Y ℝ) (x : X) (a : Y → ℝ) :
    listRank (fun y i => a y * (M i y - M x y)) ≤ M.rank :=
  (listRank_smul a (fun y => differenceMap x (M.col y))).trans
    ((listRank_map (differenceMap x) M.col).trans_eq (Matrix.finrank_span_range_col M))

variable [Fintype Z] {k : ℕ}

theorem trim_refit (z : X → Z → ℝ) (x : X) (M : Matrix X Y ℝ) (a : Y → ℝ)
    (f : Y → Key Z d → ℝ) (hk : ∀ y, DegreeLE (f y) k)
    (he : ∀ y i, eval (z i-z x) ⬝ᵥ f y = a y * (M i y - M x y)) :
    ∃ g : Y → Key Z d → ℝ, listRank g ≤ M.rank ∧
      ∀ y, DegreeLE (g y) k ∧ g y ⬝ᵥ g y ≤ f y ⬝ᵥ f y ∧
      g y (empty Z d) = f y (empty Z d) ∧
      ∀ i, eval (z i-z x) ⬝ᵥ g y = a y * (M i y - M x y) := by
  obtain ⟨g,hr,hg⟩ := trim_fit z x f hk
  simp only [he] at hr hg
  exact ⟨g,hr.trans_le (listRank_anchored M x a),hg⟩

theorem listRank_single_square {r : ℕ} {f : Y → Key Z d → ℝ} (hf : listRank f ≤ r)
    (a b : Y → ℝ) :
    listRank (fun y => flat (b y • (Matrix.of fun w (_ : Unit) =>
      (concat (f y) (f y) + a y • f y) w))) ≤ r^2+r := by
  have hh := listRank_column Unit (fun y => b y • (concat (f y) (f y) + a y • f y))
  exact hh.trans ((listRank_quadratic f a b).trans
    (Nat.add_le_add (Nat.pow_le_pow_left hf 2) hf))

end LogRank.Jet
