module

public import RankCompetition.NR01.Model

/-! The rank-balance reduction for the original real matrix. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real
namespace RankCompetition.NR01

def asMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := Matrix.of (slack n)

theorem rank_bound (n : ℕ) : (asMatrix n).rank ≤ 3 := by
  let a (i : Fin n) := ((2:ℝ)*i.val+1)*theta n
  let b (j : Fin n) := ((2:ℝ)*j.val)*theta n
  let U : Matrix (Fin n) (Fin 3) ℝ :=
    Matrix.of (fun i => ![cos (theta n), -cos (a i), -sin (a i)])
  let V : Matrix (Fin 3) (Fin n) ℝ :=
    Matrix.of (fun k j => ![(1:ℝ), cos (b j), sin (b j)] k)
  have h : asMatrix n = U * V := by
    ext i j
    simp [asMatrix,slack,entry, Matrix.mul_apply, Fin.sum_univ_succ,U,V]
    rw [sub_mul,cos_sub]
    unfold a b
    ring
  rw [h]
  simpa using (Matrix.rank_mul_le_left U V).trans (Matrix.rank_le_card_width U)

theorem factor_balance {n r : ℕ} (U : Matrix (Fin n) (Fin r) ℝ)
    (V : Matrix (Fin r) (Fin n) ℝ) (he : U * V = asMatrix n) :
    U.rank + V.rank ≤ 3+r ∧ min U.rank V.rank ≤ (3+r)/2 := by
  have h := Matrix.rank_mul_ge U V
  rw [he,Fintype.card_fin] at h
  have := rank_bound n
  omega

theorem Factors.balance {n r : ℕ} (h : Factors (slack n) r) :
    ∃ (U : Matrix (Fin n) (Fin r) ℝ) (V : Matrix (Fin r) (Fin n) ℝ),
      (∀ i k, 0 ≤ U i k) ∧ (∀ k j, 0 ≤ V k j) ∧ U * V = asMatrix n ∧
        U.rank + V.rank ≤ 3+r ∧ min U.rank V.rank ≤ (3+r)/2 := by
  obtain ⟨u,v,hu,hv,he⟩ := h
  have hmul : Matrix.of u * Matrix.of v = asMatrix n := by
    ext i j
    exact (he i j).symm
  exact ⟨_,_,hu,hv,hmul,factor_balance _ _ hmul⟩

end RankCompetition.NR01
