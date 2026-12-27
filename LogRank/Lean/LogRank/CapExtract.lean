module

public import LogRank.CapRefine
public import LogRank.EnergyBasis
public import LogRank.RealMenuCriterion

/-!
A low-dimensional part may be removed before measuring polynomial growth.
Only the residual has to satisfy the moment condition.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Caps

open Matrix Finset
variable {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool} {K d r : ℕ}

/-- A spanning coordinate list, a free low-rank part, and the residual.
The bound is on the moment matrices of the residual, not on its rank. -/
def Certificate (f : X → Y → Bool) (r K d : ℕ) : Prop :=
  ∃ (c : Fin r → Y) (A : Matrix X (Fin r) ℝ),
    Submodule.span ℝ (Set.range ((bitMatrix f).col ∘ c)) =
      Submodule.span ℝ (Set.range (bitMatrix f).col) ∧
    A.rank + 1 ≤ (r+1)/2 ∧
    (∀ x, normSq ((bitMatrix f).row x ∘ c - A.row x) ≤ (r:ℝ)+1) ∧
    Control (fun x => (bitMatrix f).row x ∘ c - A.row x) d K

omit [Fintype X] [Fintype Y] in
theorem coordinate_le {v : Fin r → ℝ} (j : Fin r) : (v j)^2 ≤ normSq v := by
  rw [sq]
  exact single_le_sum (f := fun i => v i * v i) (fun _ _ => mul_self_nonneg _) (mem_univ _)

omit [Fintype Y] in
theorem Certificate.extracts (hc : Certificate f r K d) (hK : 0 < K) (hd : 0 < d) :
    Extracts (Thin f (shrink r)) (size K d r) := by
  obtain ⟨c,A,hc,hA,hs,hm⟩ := hc
  intro S
  obtain ⟨U,hu,hc',z,hz⟩ := hm.refine_many hK hd S 0
    (show (0:ℝ) ≤ r+1 by positivity) (fun x _ => by rw [sub_zero]; exact hs x)
    (depth K r)
  refine ⟨U,hu,hc',?_⟩
  let g (x : ↥U) (i : Fin r) := f x.val (c i)
  let N := A.submatrix (Subtype.val : ↥U → X) id
  let L := Matrix.of fun (_ : ↥U) i => -z i
  have hL : L.rank ≤ 1 := by
    have hh : Submodule.span ℝ (Set.range L.row) ≤
        Submodule.span ℝ ({-z} : Set (Fin r → ℝ)) := by
      apply Submodule.span_mono
      rintro _ ⟨i,rfl⟩
      rfl
    rw [← finrank_span_range_row]
    exact (Submodule.finrank_mono hh).trans (by
      simpa using finrank_span_le_card (R := ℝ) ({-z} : Set (Fin r → ℝ)))
  have hN : N.rank ≤ A.rank := rank_submatrix_le _ _ _
  have he : (N-L).rank ≤ (r+1)/2 := (rank_sub N L).trans ((Nat.add_le_add hN hL).trans hA)
  change ((bitMatrix f).submatrix (Subtype.val : ↥U → X) id).rank ≤ _
  rw [Energy.basis_rank _ c hc]
  apply rank_round_table (f := g) _ he
  intro x j
  have hx := (coordinate_le j).trans_lt ((hz x.val x.property).trans_lt (accuracy hK))
  rw [← sq_abs] at hx
  have ht := lt_of_pow_lt_pow_left₀ 2 (cubicRadius_pos r).le hx
  simpa [N,L,Matrix.row_apply,g,sub_eq_add_neg,add_assoc,add_comm,add_left_comm] using ht

theorem size_pos (K d r : ℕ) : 0 < size K d r :=
  pow_pos (Nat.succ_pos _) _

theorem Certificate.menu (hc : Certificate f r K d) (hK : 0 < K) (hd : 0 < d) :
    realMenuError f (shrink r) (size K d r * ((bitMatrix f).rank+1)) = 0 :=
  (realMenu_zero_iff f _ (Nat.mul_pos (size_pos _ _ _) (Nat.succ_pos _))).mpr
    ((hc.extracts hK hd).thin_library (size_pos _ _ _))

end LogRank.Caps
