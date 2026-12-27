module

public import LogRank.PivotRecovery

/-! Count the quadratics on a minimal set of generators.
Evaluation on all pair sums (including the diagonals) distinguishes
every symmetric coefficient, even in a fixed relative quotient. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Paired

open ProductGrowth Module Submodule Finset
variable {n : ℕ}

theorem multiplicity_in (i : Fin n) : multiplicityAt i ∈ family multiplicityAt :=
  subset_span (Set.mem_range_self i)

theorem unit_in (n : ℕ) : (1 : Upper n → ℝ) ∈ family multiplicityAt := by
  have hs : (∑ i : Fin n, multiplicityAt i) ∈ family multiplicityAt :=
    Submodule.sum_mem _ (fun i _ => multiplicity_in i)
  have he : (∑ i : Fin n, multiplicityAt i) = (2:ℝ) • (1 : Upper n → ℝ) := by
    funext p
    simp [Finset.sum_apply,multiplicityAt,Finset.sum_add_distrib]
    norm_num
  exact (Submodule.smul_mem_iff _ (show (2:ℝ) ≠ 0 by norm_num)).mp (he ▸ hs)

theorem pair_isolate (p : Upper n) :
    Pi.single p (1:ℝ) ∈ family multiplicityAt * family multiplicityAt := by
  let i := p.val.1
  let j := p.val.2
  have h : i ≤ j := p.property
  by_cases e : i = j
  · have he : (2:ℝ) • Pi.single p (1:ℝ) =
        multiplicityAt i * multiplicityAt i - multiplicityAt i * 1 := by
      funext q
      by_cases eq : q = p
      · subst q
        change p.val.1 = p.val.2 at e
        simp [multiplicityAt,i,e]
        norm_num
      have ht : ¬(i = q.val.1 ∧ i = q.val.2) := by
        rintro ⟨h₁,h₂⟩
        exact eq (Subtype.ext (Prod.ext h₁.symm (h₂.symm.trans e)))
      simp only [Pi.smul_apply,smul_eq_mul,Pi.single_eq_of_ne eq,Pi.sub_apply,Pi.mul_apply,
        Pi.one_apply,multiplicityAt]
      split_ifs <;> norm_num
      omega
    apply (Submodule.smul_mem_iff _ (show (2:ℝ) ≠ 0 by norm_num)).mp
    rw [he]
    exact Submodule.sub_mem _ (mul_mem_mul (multiplicity_in i) (multiplicity_in i))
      (mul_mem_mul (multiplicity_in i) (unit_in n))
  have he : Pi.single p (1:ℝ) = multiplicityAt i * multiplicityAt j := by
    funext q
    by_cases eq : q = p
    · subst q
      change p.val.1 ≠ p.val.2 at e
      simp [multiplicityAt,i,j,e,Ne.symm e]
    have ht : ¬(i = q.val.1 ∧ j = q.val.2) := by
      rintro ⟨h₁,h₂⟩
      exact eq (Subtype.ext (Prod.ext h₁.symm h₂.symm))
    have ho := q.property
    simp only [Pi.single_eq_of_ne eq,Pi.mul_apply,multiplicityAt]
    split_ifs <;> norm_num <;> omega
  rw [he]
  exact mul_mem_mul (multiplicity_in i) (multiplicity_in j)

theorem pair_total (n : ℕ) :
    family (multiplicityAt (n := n)) * family multiplicityAt = ⊤ := by
  apply eq_top_iff.mpr
  intro z _
  have he : z = ∑ i, z i • Pi.single i (1:ℝ) := by
    funext p
    simp [Finset.sum_apply,Pi.single_apply]
  rw [he]
  exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (pair_isolate i))

variable {X : Type} [Fintype X] {P L V : Space X} {u : X → ℝ}

theorem pair_space (C : Space X) :
    2*dim (C*C) ≤ dim C * dim C + dim C := by
  have hs : family (symmetric (coords C)) = C*C := by rw [symmetric_span,coords_span]
  rw [← hs]
  exact (Nat.mul_le_mul_left 2 (finrank_range_le_card _)).trans_eq (upper_card _)

theorem Pivot.free (h : Pivot L V P u) :
    let C := P ⊔ line u
    2*inc L (C*C) = dim C * dim C + dim C := by
  let C := P ⊔ line u
  have hk := h.recover (sums_mem C)
  rw [sums_rows,pair_total] at hk
  have h₁ : Fintype.card (Upper (finrank ℝ C)) ≤ inc L (C*C) := by
    unfold dim at hk
    rw [finrank_top,finrank_pi] at hk
    exact hk
  have h₂ : inc L (C*C) ≤ dim (C*C) :=
    Nat.sub_le_iff_le_add'.mpr (dim_sup _ _)
  exact le_antisymm ((Nat.mul_le_mul_left 2 h₂).trans (pair_space C))
    ((upper_card (finrank ℝ C)).symm.le.trans (Nat.mul_le_mul_left 2 h₁))

theorem free_generators (L V : Space X) :
    ∃ C, Least L V C ∧ 2*inc L (C*C) = dim C * dim C + dim C := by
  rcases pivot_exists L V with h | ⟨P,u,h⟩
  · exact ⟨_,h,by simp only [dim_bot,Submodule.mul_bot,inc,sup_bot_eq,Nat.sub_self,
      Nat.add_zero,Nat.mul_zero]⟩
  exact ⟨_,h.2.2.1,h.free⟩

theorem Least.size {C : Space X} (h : Least L V C) :
    dim C * dim C + dim C ≤ 2*inc L (V*V) := by
  obtain ⟨T,ht,he⟩ := free_generators L V
  have hd := h.2.2 _ ht.1 ht.2.1
  have hl := ProductGrowth.mono (sup_le_sup (le_refl L) (prod_le ht.1 ht.1))
  apply (Nat.add_le_add (Nat.mul_le_mul hd hd) hd).trans
  rw [← he]
  exact Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hl _)

end LogRank.Paired
