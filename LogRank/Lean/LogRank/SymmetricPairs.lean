module

public import LogRank.DualCut

/-! Retain one copy of each symmetric pair in a square. Off-diagonal
entries have coefficient two, which is invertible over the reals. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Paired

open ProductGrowth Finset
variable {X Y : Type} {n : ℕ}

abbrev Upper (n : ℕ) := {p : Fin n × Fin n // p.1 ≤ p.2}

def multiplicity (p : Fin n × Fin n) : ℝ := if p.1 = p.2 then 1 else 2

theorem upper_sum (w : Fin n × Fin n → ℝ) (hw : ∀ p, w p.swap = w p) :
    ∑ p : Upper n, multiplicity p.val * w p.val = ∑ p, w p := by
  let h (p : Fin n × Fin n) := if p.1 ≤ p.2 then multiplicity p * w p else 0
  have he : ∑ p : Upper n, multiplicity p.val * w p.val = ∑ p, h p := by
    unfold h
    rw [← sum_filter]
    symm
    exact sum_subtype _ (fun p => by simp) (fun p => multiplicity p * w p)
  have hd : ∑ p : Fin n × Fin n, h p.swap = ∑ p, h p := Equiv.sum_comp (Equiv.prodComm _ _) h
  have hl (p) : h p + h p.swap = w p + w p := by
    unfold h multiplicity
    rw [hw]
    rcases lt_trichotomy p.1 p.2 with ht|ht|ht
    · simp [ht.le,ht.ne,not_le_of_gt ht,two_mul]
    · simp [ht]
    simp [ht.le,ht.ne,not_le_of_gt ht,two_mul]
  have hh := sum_congr (s₁ := univ) rfl (fun p _ => hl p)
  rw [sum_add_distrib,hd,sum_add_distrib] at hh
  rw [he]
  linarith

theorem upper_card (n : ℕ) : 2*Fintype.card (Upper n) = n*n+n := by
  have h := upper_sum (n := n) (fun _ => 1) (fun _ => rfl)
  have hd : (∑ p : Upper n, if p.val.1 = p.val.2 then (1:ℝ) else 0) = n := by
    let D := univ.filter (fun p : Upper n => p.val.1 = p.val.2)
    let g (i : Fin n) : Upper n := ⟨(i,i),le_rfl⟩
    have he : D = univ.image g := by
      ext p
      rw [mem_filter,mem_image]
      exact ⟨fun hp => ⟨p.val.1,mem_univ _,Subtype.ext (Prod.ext rfl hp.2)⟩,
        by rintro ⟨i,_,rfl⟩; exact ⟨mem_univ _,rfl⟩⟩
    have hi : Function.Injective g := fun i j h => congrArg (fun p => p.val.1) h
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,
      show D.card = n by rw [he,card_image_of_injective _ hi,card_univ,Fintype.card_fin]]
  have he : (∑ p : Upper n, (2:ℝ)) = (n:ℝ)*n+n := by
    have hi (p : Upper n) : (2:ℝ) =
        multiplicity p.val * 1 + (if p.val.1 = p.val.2 then (1:ℝ) else 0) := by
      unfold multiplicity
      split <;> norm_num
    rw [sum_congr rfl (fun p _ => hi p),sum_add_distrib,h,hd,sum_const,card_univ,
      Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,mul_one,Nat.cast_mul]
  simp only [sum_const,card_univ,nsmul_eq_mul] at he
  rw [mul_comm] at he
  exact_mod_cast he

def symmetric (u : Fin n → X → ℝ) (p : Upper n) := pairs u u p.val

theorem symmetric_span (u : Fin n → X → ℝ) :
    family (symmetric u) = family u * family u := by
  rw [← pairs_span]
  apply le_antisymm (Submodule.span_mono ?_) (Submodule.span_mono ?_)
  · rintro _ ⟨p,rfl⟩
    exact ⟨p.val,rfl⟩
  rintro _ ⟨p,rfl⟩
  rcases le_total p.1 p.2 with h|h
  · exact ⟨⟨p,h⟩,rfl⟩
  exact ⟨⟨p.swap,h⟩,mul_comm _ _⟩

theorem reweight {I : Type} (u : I → X → ℝ) (a : I → ℝ) (ha : ∀ i, a i ≠ 0) :
    family (fun i => a i • u i) = family u := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  have h : a i • u i ∈ family (fun j => a j • u j) :=
    Submodule.subset_span (Set.mem_range_self i)
  simpa only [inv_smul_smul₀ (ha i)] using! Submodule.smul_mem _ (a i)⁻¹ h

theorem blend_symmetric (u : Fin n → X → ℝ) (a : Fin n → Y → ℝ) (x : X) (y : Y) :
    blend (symmetric u) (fun p => multiplicity p.val • symmetric a p) x y =
      blend u a x y ^ 2 := by
  let w := fun p => pairs u u p x * pairs a a p y
  have hw (p : Fin n × Fin n) : w p.swap = w p := by
    simp only [w,pairs,Pi.mul_apply,Prod.fst_swap,Prod.snd_swap]
    ring
  rw [pow_two,← blend_product]
  apply Eq.trans _ (upper_sum w hw)
  exact sum_congr rfl fun p _ => by
    change symmetric u p x * (multiplicity p.val * symmetric a p y) =
      multiplicity p.val * (symmetric u p x * symmetric a p y)
    ring

theorem symmetric_dim [Fintype X] (U : Space X) :
    2*dim (U*U) ≤ dim U*dim U + dim U := by
  rw [← upper_card]
  apply Nat.mul_le_mul_left
  have he : family (symmetric (coords U)) = U*U := by
    rw [symmetric_span,coords_span]
  exact (congrArg dim he.symm).trans_le (finrank_range_le_card _)

end LogRank.Paired
