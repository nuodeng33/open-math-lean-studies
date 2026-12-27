module

public import LogRank.SymmetricPairs

/-!
A sharp count of mixed and pure slots meeting one side of a cut.
A product increment on that side and the loss of quadratic features
on the opposite side draw on the same budget.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank.Paired
open ProductGrowth Finset Matrix Module
variable {X Y J : Type} [Fintype X] [Fintype Y] [Fintype J]
    {n : ℕ} {f : X → Y → Bool} {U : Space X}

def loss (V W : Space X) := dim (V*V) - dim (W*W)

omit [Fintype X] in
theorem join_split (U W : Space X) :
    W*W ⊔ U*(U ⊔ W) = (U ⊔ W)*(U ⊔ W) := by
  rw [Submodule.sup_mul,Submodule.mul_sup W U W,mul_comm W U,
    Submodule.mul_sup U U W]
  simp only [sup_left_comm,sup_comm]
  rw [← sup_assoc (U*W) (U*W),sup_idem]

theorem paired_slots (L : Space X) (u : Fin n → X → ℝ) (a : Fin n → Y → ℝ) (v : J → X → ℝ) (b : J → Y → ℝ)
    (hl : ∀ y, (fun x => (blend u a x y + blend v b x y)^2) ∈ L) :
    inc L (family u * (family u ⊔ family v)) +
      loss (family a ⊔ family b) (family b) ≤
        Fintype.card (Upper n) + n * Fintype.card J := by
  let p := Sum.elim (symmetric u) (pairs u v)
  let q := Sum.elim (fun z : Upper n => multiplicity z.val • symmetric a z)
    (fun z => (2:ℝ) • pairs a b z)
  have hp : family p = family u * (family u ⊔ family v) := by
    unfold p
    rw [family_join,symmetric_span,pairs_span,Submodule.mul_sup]
  have hq : family q = family a * (family a ⊔ family b) := by
    have hm (z : Upper n) : multiplicity z.val ≠ 0 := by
      unfold multiplicity
      split <;> norm_num
    unfold q
    rw [family_join,reweight _ _ hm,reweight _ (fun _ => (2:ℝ)) (fun _ => by norm_num),
      symmetric_span,pairs_span,Submodule.mul_sup]
  let R := fun x y => -(blend v b x y * blend v b x y)
  have hr (x) : R x ∈ family b * family b := by
    have hh : blend v b x ∈ family b := by
      rw [show blend v b x = fun y => blend b v y x by funext y; simp [blend,mul_comm]]
      exact blend_mem b v x
    exact Submodule.neg_mem _ (Submodule.mul_mem_mul hh hh)
  have h (x y) : blend p q x y = (blend u a x y + blend v b x y)^2 + R x y := by
    have h1 : blend p q x y = blend (symmetric u)
        (fun z : Upper n => multiplicity z.val • symmetric a z) x y +
          2*blend (pairs u v) (pairs a b) x y := by
      simp only [blend,p,q,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Pi.smul_apply,
        smul_eq_mul,Finset.mul_sum,mul_left_comm]
    rw [h1,blend_symmetric,blend_product]
    unfold R
    ring
  have hh := rank_mod p q _ _ (fun x y => (blend u a x y + blend v b x y)^2) R hl hr h
  rw [hp,hq,inc,inc,join_split,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] at hh
  exact hh

theorem square_cut (f : X → Y → Bool) (hU : U ≤ columns f) :
    2*(inc (columns f) (columns f * U) +
      loss (columns (Function.swap f)) (cut f U)) + dim U * dim U ≤
        2*(bitMatrix f).rank * dim U + dim U := by
  obtain ⟨W,hW,hk⟩ := difference hU
  obtain ⟨a,b,he⟩ := split hW
  have hl := cut_contained a b (coords W) he
  have ha : dim (family a) ≤ dim U :=
    (finrank_range_le_card a).trans (Fintype.card_fin _).le
  have hb : dim (family b) ≤ dim W :=
    (finrank_range_le_card b).trans (Fintype.card_fin _).le
  have hm := ProductGrowth.mono hl
  have hn := cut_lower f U
  rw [dim_columns] at hk
  have hcut : cut f U = family b :=
    Submodule.eq_of_le_of_finrank_le hl (by change dim (family b) ≤ dim (cut f U); omega)
  have ho : columns (Function.swap f) = family a ⊔ family b := by
    apply Submodule.eq_of_le_of_finrank_le (opposite_span _ _ _ _ he)
    change dim _ ≤ dim _
    rw [dim_columns,swap_rank]
    exact (dim_sup _ _).trans ((Nat.add_le_add ha hb).trans_eq hk)
  have hl' (y) : (fun x => (blend (coords U) a x y + blend (coords W) b x y)^2)
      ∈ columns f := by
    rw [show (fun x => (blend (coords U) a x y + blend (coords W) b x y)^2) =
      (bitMatrix f).col y by funext x; rw [← he]; simp [Matrix.col_apply]]
    exact Submodule.subset_span (Set.mem_range_self _)
  have ht := paired_slots _ _ _ _ _ hl'
  rw [coords_span,coords_span,hW,← ho,← hcut,Fintype.card_fin] at ht
  rw [mul_comm (columns f)]
  apply le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 ht) _)
  rw [Nat.mul_add,upper_card,← hk]
  unfold dim
  exact le_of_eq (by ring)

end LogRank.Paired
