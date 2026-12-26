module

public import RA18.SparseIndexColumn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Nonnegative chart entries and overlap of supports follow from
the joint moment identities and the single exchanges they force. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Index.Normal
open Matrix Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ}
    {Q : Chart ι r} {g : ℝ} {u : Fin r → ℝ} {v : Q.J → ℝ}

theorem nonneg (h : Normal Q g u v) (k : Fin r) (j : Q.J) : 0 ≤ Q.T k j := by
  obtain ⟨P⟩ := prices_exist h
  have hup := (P.interior h).1
  have hvp := (P.exterior h).1
  by_contra! hk
  let f := fun i => Q.T i j / u i
  obtain ⟨i,_,hmin⟩ := exists_min_image univ f ⟨k,mem_univ _⟩
  have ht : f i < 0 := (hmin k (mem_univ _)).trans_lt (div_neg_of_neg_of_pos hk (hup k))
  have hi : f i * u i = Q.T i j := div_mul_cancel₀ _ (hup i).ne'
  obtain ⟨l,hl⟩ := h.single i
  by_cases he : j = l
  · subst l
    have hq := Chart.entry_bound hl
    have hg : 0 < g := zero_lt_one.trans h.large
    have hn : Q.T i j < 0 := hi ▸ mul_neg_of_neg_of_pos ht (hup i)
    have hp : 0 < g*u i*v j := mul_pos (mul_pos hg (hup i)) (hvp j)
    have hh : -1 < Q.T i j := by linarith only [hp,h.entry i j]
    have hs := mul_neg_of_neg_of_pos (show Q.T i j - 1 < 0 by linarith) (show 0 < Q.T i j + 1 by linarith)
    linarith only [hq,hs]
  let a := Q.Tᵀ j - f i • u
  have h0 : a i = 0 := by
    change Q.T i j - f i*u i = 0
    exact sub_eq_zero.mpr hi.symm
  have ha (m) : 0 ≤ a m :=
    sub_nonneg.mpr ((le_div_iff₀ (hup m)).mp (hmin m (mem_univ _)))
  exact (P.lower_column h j a ha ht rfl).not_ge (h.upper_column (hup i) j he hl a h0 rfl)

theorem covers (h : Normal Q g u v) (i : Fin r) : ∃ j, 0 < Q.T i j := by
  obtain ⟨P⟩ := prices_exist h
  by_contra! hn
  have he : Q.T i = 0 := funext fun j => le_antisymm (hn j) (h.nonneg i j)
  have hz : (Q.T * P.B) i = 0 := by
    change Q.T i ᵥ* P.B = _
    rw [he,zero_vecMul]
  have hp := (P.interior h).2.1 i
  rw [hz,zero_dotProduct] at hp
  exact hp.false

theorem overlaps (h : Normal Q g u v) (j k : Q.J) :
    ∃ i, 0 < Q.T i j ∧ 0 < Q.T i k := by
  obtain ⟨P⟩ := prices_exist h
  have hp : 0 < (Q.Tᵀ * P.X) j ⬝ᵥ (Q.Tᵀ * P.X) k := by
    by_cases he : j=k
    · rw [he,← sq_dot,P.TX_sq]
      exact sub_pos.mpr (Q.e_lt _)
    exact (P.exterior h).2.2 j k he
  by_contra! hn
  apply hp.not_ge
  have he : (Q.Tᵀ * P.X) j ⬝ᵥ (Q.Tᵀ * P.X) k =
      ∑ i, ∑ l, Q.T i j*Q.T l k*(P.X i ⬝ᵥ P.X l) := by
    have eq' := P.bilinear (Q.Tᵀ j) (Q.Tᵀ k)
    rw [mulVec_transpose,mulVec_transpose] at eq'
    exact eq'
  rw [he]
  refine sum_nonpos fun i _ => sum_nonpos fun l _ => ?_
  by_cases hil : i = l
  · subst l
    rcases (h.nonneg i j).eq_or_lt with hj|hj
    · rw [← hj,zero_mul,zero_mul]
    rw [le_antisymm (hn i hj) (h.nonneg i k),mul_zero,zero_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (h.nonneg i j) (h.nonneg l k))
    (P.negative h i l hil).le

end RA18.Weight.Index.Normal
