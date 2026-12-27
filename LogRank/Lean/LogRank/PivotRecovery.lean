module

public import LogRank.JointRate

/-! If the columns of a family of evaluations lie in a chosen
minimal generating subspace, their squares retain a full set of
independent directions even after passing to the quotient. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Paired

open ProductGrowth Module Submodule Matrix
variable {X Y : Type} [Fintype X] [Fintype Y] {L V P C : Space X}
    {u : X → ℝ} {D : Y → X → ℝ}

theorem square_projection (L C : Space X) (hd : ∀ y, D y ∈ C) :
    ∃ B : Space Y, SquareLaw L B D ∧ dim B ≤ inc L (C*C) := by
  obtain ⟨T,ht,he⟩ := difference (le_sup_left : L ≤ L ⊔ C*C)
  have hh (y) : ∃ l ∈ L, ∃ r ∈ T, l + r = D y ^ 2 := by
    apply mem_sup.mp
    rw [ht,pow_two]
    exact (le_sup_right : C*C ≤ L ⊔ C*C) (mul_mem_mul (hd y) (hd y))
  choose l hl r hr eq using hh
  let M := Matrix.of (fun x y => r y x)
  refine ⟨family M.row,⟨fun x y => l y x,fun x y => r y x,hl,
    fun x => subset_span (Set.mem_range_self x),fun x y => (congrFun (eq y) x).symm⟩,?_⟩
  have hm : family M.col ≤ T := span_le.mpr (by rintro _ ⟨y,rfl⟩; exact hr y)
  have ht' : dim (family M.row) = dim (family M.col) :=
    (finrank_span_range_row M).trans (finrank_span_range_col M).symm
  rw [ht']
  exact (ProductGrowth.mono hm).trans (by unfold inc; omega)

theorem Pivot.recover (h : Pivot L V P u) (hd : ∀ y, D y ∈ P ⊔ line u) :
    dim (rows D * rows D) ≤ inc L ((P ⊔ line u)*(P ⊔ line u)) := by
  obtain ⟨B,hs,hn⟩ := square_projection L _ hd
  exact (ProductGrowth.mono (h.product hs hd)).trans hn

def sums (C : Space X) (p : Upper (finrank ℝ C)) : X → ℝ :=
  coords C p.val.1 + coords C p.val.2

theorem sums_mem (C : Space X) (p : Upper (finrank ℝ C)) : sums C p ∈ C :=
  C.add_mem ((finBasis ℝ C p.val.1).property) ((finBasis ℝ C p.val.2).property)

theorem sums_full (C : Space X) : family (sums C) = C := by
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨p,rfl⟩
    exact sums_mem C p
  apply (coords_span C).ge.trans
  apply span_le.mpr
  rintro _ ⟨i,rfl⟩
  apply (Submodule.smul_mem_iff _ (by norm_num : (2:ℝ) ≠ 0)).mp
  rw [two_smul]
  exact subset_span (Set.mem_range_self (f := sums C) ⟨(i,i),le_rfl⟩)

theorem rows_dim (D : Y → X → ℝ) : dim (rows D) = dim (family D) := by
  let M := Matrix.of D
  exact (finrank_span_range_col M).trans (finrank_span_range_row M).symm

variable {n : ℕ}

def multiplicityAt (i : Fin n) (p : Upper n) : ℝ :=
  (if i = p.val.1 then 1 else 0) + (if i = p.val.2 then 1 else 0)

theorem sums_rows (C : Space X) :
    rows (sums C) = family (multiplicityAt (n := finrank ℝ C)) := by
  apply Submodule.eq_of_le_of_finrank_le
  · apply span_le.mpr
    rintro _ ⟨x,rfl⟩
    have hx := blend_mem (multiplicityAt (n := finrank ℝ C)) (coords C) x
    change (fun p => sums C p x) ∈ family _
    convert hx using 1
    funext p
    simp [blend,sums,multiplicityAt,add_mul,Finset.sum_add_distrib]
  change dim _ ≤ dim _
  rw [rows_dim,sums_full]
  exact (finrank_range_le_card _).trans (Fintype.card_fin _).le

end LogRank.Paired
