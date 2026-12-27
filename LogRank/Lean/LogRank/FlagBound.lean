module

public import LogRank.FlagSplit

/-! A nested pair of cuts has a common rank budget *after*
deducting all pairs already charged to the first subspace. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Paired

open ProductGrowth Matrix Module Exceptional
variable {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool}
    {P U V T L : Space X}

omit [Fintype X] in
theorem residual_square {m p : X → ℝ} (hP : P ≤ V) (hL : V ⊔ V*P ≤ L)
    (hm : m ∈ V) (hp : p ∈ P) (he : ∀ x, m x ^ 2 = m x) :
    (fun x => (m x - p x)^2) ∈ L := by
  have h : m - (2:ℝ) • (m*p) + p*p ∈ L := Submodule.add_mem _ (Submodule.sub_mem _
    ((le_sup_left.trans hL) hm)
    (Submodule.smul_mem _ _ ((le_sup_right.trans hL) (Submodule.mul_mem_mul hm hp))))
      ((le_sup_right.trans hL) (Submodule.mul_mem_mul (hP hp) hp))
  convert h using 1
  funext x
  simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply]
  rw [sub_sq,he]
  ring

omit [Fintype X] in
theorem inc_tail (he : P ⊔ U ⊔ T = V) (hL : V ⊔ V*P ≤ L) :
    inc L (U * (U ⊔ T)) = inc L (V*U) := by
  have hh : U * P ≤ L :=
    (prod_le ((le_sup_right.trans le_sup_left).trans he.le) le_rfl).trans
      (le_sup_right.trans hL)
  rw [inc,inc,mul_comm V U,← he,sup_assoc P,Submodule.mul_sup U P,← sup_assoc L,
    sup_eq_left.mpr hh]

/-- Simultaneous cost of the flag P ≤ P+U and the reverse flag
on the opposite side. The left quotient L can be enlarged freely. -/
theorem flag_bound (f : X → Y → Bool) (hP : P ≤ columns f) (hU : U ≤ columns f)
    (hd : P ⊓ U = ⊥) (hL : columns f ⊔ columns f * P ≤ L) :
    2*(inc L (columns f * U) + loss (cut f P) (cut f (P ⊔ U)) + dim P * dim U) +
       dim U * dim U ≤ 2*(bitMatrix f).rank * dim U + dim U := by
  obtain ⟨T,ht,he⟩ := difference (sup_le hP hU)
  rw [dim_columns] at he
  have hh := plus P U
  rw [hd,dim_bot,Nat.add_zero] at hh
  have hf := he
  rw [hh] at hf
  obtain ⟨a,b,c,h₁,h₂,h⟩ := flag_pieces ht hf he
  have hx (y) : (fun x => (blend (coords U) b x y + blend (coords T) c x y)^2) ∈ L := by
    have hm : (fun x => bitMatrix f x y) ∈ columns f :=
      Submodule.subset_span (Set.mem_range_self y)
    have hp : (fun x => blend (coords P) a x y) ∈ P := (coords_span _).le (blend_mem _ _ y)
    convert residual_square hP hL hm hp (by intro x; simp) using 1
    funext x
    rw [h]
    ring
  have hk := paired_slots _ _ _ _ _ hx
  rw [coords_span,coords_span,inc_tail ht hL,← h₁,← h₂,Fintype.card_fin] at hk
  apply le_trans (Nat.add_le_add_right
    (Nat.mul_le_mul_left 2 (Nat.add_le_add_right hk _)) _)
  rw [Nat.mul_add,Nat.mul_add 2 (Fintype.card _),upper_card,← hf]
  unfold dim
  exact le_of_eq (by ring)

/-- Equality in the scalar estimate is already enough for a violation
of Outside, so the obstruction uses a strict inequality. -/
theorem flag_cost {S : Space X} {H : ℕ}
    (hP : P ≤ columns f) (hU : U ≤ columns f) (hd : P ⊓ U = ⊥)
    (hS : P ≤ S) (h₁ : 1 ≤ S) (hp : 0 < dim U)
    (h : H*(dim (columns f)*dim U) <
      H*extra (columns f) S U + dim (columns f)*dim U) :
    H*(2*(loss (cut f P) (cut f (P ⊔ U)) + dim P * dim U) + dim U*(dim U-1)) <
      2*(bitMatrix f).rank * dim U := by
  have hl : columns f ⊔ columns f * P ≤ overhead (columns f) S := by
    apply sup_le _ (prod_le le_sup_left hS)
    simpa only [mul_one] using prod_le (le_sup_left : columns f ≤ columns f ⊔ 1) h₁
  have hk := flag_bound f hP hU hd hl
  have hz : dim U * (dim U-1) + dim U = dim U * dim U := by
    rw [Nat.mul_sub,Nat.mul_one]
    exact Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ hp)
  rw [← hz,add_assoc (inc _ _),Nat.mul_add,Nat.mul_assoc 2 (bitMatrix f).rank] at hk
  change H*(dim (columns f)*dim U) <
    H*inc (overhead (columns f) S) (columns f*U) + dim (columns f)*dim U at h
  rw [dim_columns] at h
  rw [Nat.mul_assoc 2 (bitMatrix f).rank]
  nlinarith only [h,Nat.mul_le_mul_left H hk]

end LogRank.Paired
