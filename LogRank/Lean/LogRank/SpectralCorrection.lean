module

public import LogRank.GramProtocol
public import Mathlib.Analysis.Matrix.Spectrum

/-! Select the smaller of the positive and negative spectral parts
as a low-rank correction. Null eigenvalues cost nothing. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BinaryGrowth

open Matrix Unitary
variable {X : Type} [Fintype X] [DecidableEq X] {M : Matrix X X ℝ}

def rebuild (U : Matrix X X ℝ) (d : X → ℝ) := U * diagonal d * Uᵀ

theorem rebuild_gram (U : Matrix X X ℝ) (d : X → ℝ) (hd : ∀ i, 0 ≤ d i) :
    rebuild U d = gram (fun i x => U x i * Real.sqrt (d i)) := by
  ext x y
  rw [rebuild,Matrix.mul_apply]
  change _ = ∑ i, U x i*Real.sqrt (d i)*(U y i*Real.sqrt (d i))
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_diagonal,transpose_apply]
  calc
    _ = U x i * U y i * (Real.sqrt (d i))^2 := by rw [Real.sq_sqrt (hd i)]; ring
    _ = _ := by ring

theorem rebuilt (h : M.IsHermitian) :
    M = rebuild h.eigenvectorUnitary h.eigenvalues := by
  have he := h.spectral_theorem
  rw [conjStarAlgAut_apply] at he
  simpa only [rebuild,Function.comp_def,RCLike.ofReal_real_eq_id,id_eq,
    Matrix.star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial] using he

theorem rebuild_sub (U : Matrix X X ℝ) (d e : X → ℝ) :
    rebuild U d - rebuild U e = rebuild U (d-e) := by
  rw [rebuild,rebuild,rebuild,← sub_mul,← mul_sub,diagonal_sub]
  rfl

theorem rebuild_rank (U : Matrix X X ℝ) (d : X → ℝ) :
    (rebuild U d).rank ≤ Fintype.card {i // d i ≠ 0} := by
  rw [rebuild,← Matrix.rank_diagonal]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

def minority (h : M.IsHermitian) :=
  min (Fintype.card {i // h.eigenvalues i < 0}) (Fintype.card {i // 0 < h.eigenvalues i})

theorem correction (h : M.IsHermitian) :
    ∃ (L : Matrix X X ℝ) (a : X → X → ℝ),
      L.rank ≤ minority h ∧ (M-L = gram a ∨ L-M = gram a) := by
  let d := h.eigenvalues
  let U := (h.eigenvectorUnitary : Matrix X X ℝ)
  have hm : M = rebuild U d := rebuilt h
  rcases le_total (Fintype.card {i // d i < 0}) (Fintype.card {i // 0 < d i}) with hx|hx
  · let e := fun i => min (d i) 0
    refine ⟨rebuild U e,(fun i x => U x i * Real.sqrt ((d-e) i)),?_,Or.inl ?_⟩
    · exact (rebuild_rank _ _).trans ((Fintype.card_le_of_injective
        (fun i : {i // e i ≠ 0} => (⟨i.val,by
          by_contra! hh
          exact i.property (min_eq_right hh)⟩ : {i // d i < 0}))
          (fun _ _ h => Subtype.ext (congrArg (fun j : {j // d j < 0} => j.val) h))).trans_eq (min_eq_left hx).symm)
    rw [hm,rebuild_sub]
    exact rebuild_gram U (d-e) (fun i => sub_nonneg.mpr (min_le_left _ _))
  let e := fun i => max (d i) 0
  refine ⟨rebuild U e,(fun i x => U x i * Real.sqrt ((e-d) i)),?_,Or.inr ?_⟩
  · exact (rebuild_rank _ _).trans ((Fintype.card_le_of_injective
      (fun i : {i // e i ≠ 0} => (⟨i.val,by
        by_contra! hh
        exact i.property (max_eq_right hh)⟩ : {i // 0 < d i}))
        (fun _ _ h => Subtype.ext (congrArg (fun j : {j // 0 < d j} => j.val) h))).trans_eq (min_eq_right hx).symm)
  rw [hm,rebuild_sub]
  exact rebuild_gram U (e-d) (fun i => sub_nonneg.mpr (le_max_left _ _))

end LogRank.BinaryGrowth
