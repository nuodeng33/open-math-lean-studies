module

public import LogRank.SparseRows
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Prod

/-! Bucket the basis rows, remembering only the set of touched
buckets of each surviving column. One class has many columns and
its nonzero entries lie on few basis rows. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank.Sparse

variable {Y : Type} {e B D h r Q c : ℕ}

/-- Choose a large class of columns, allowing an empty initial set. -/
theorem large_class {I : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    (G : Finset Y) (a : Y → I) :
    ∃ i : I, G.card ≤ Fintype.card I * (G.filter fun y => a y = i).card := by
  let w (i : I) := (G.filter fun y => a y = i).card
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image w Finset.univ_nonempty
  have he : G.card = ∑ j, w j :=
    Finset.card_eq_sum_card_fiberwise (f := a) (fun _ _ => Finset.mem_univ _)
  refine ⟨i,he.trans_le ?_⟩
  simpa only [Finset.card_univ,smul_eq_mul] using Finset.sum_le_card_nsmul Finset.univ w (w i) hi

/-- Embed e rows into B buckets of capacity D. If each column on G
touches at most h rows, one class needs at most hD rows in total. -/
theorem bucket (M : Matrix (Fin e) Y ℝ) (G : Finset Y)
    (hs : ∀ y ∈ G, (colSupport M y).card ≤ h) (he : e ≤ B*D) :
    ∃ V : Finset Y, V ⊆ G ∧ G.card ≤ 2^B * V.card ∧
      (M.submatrix id (Subtype.val : ↥V → Y)).rank ≤ h*D := by
  have hcard : Fintype.card (Fin e) ≤ Fintype.card (Fin B × Fin D) := by
    simpa only [Fintype.card_prod,Fintype.card_fin] using he
  obtain ⟨φ⟩ := Function.Embedding.nonempty_of_card_le hcard
  let p (i : Fin e) := (φ i).1
  let a (y : Y) := (colSupport M y).image p
  obtain ⟨S,hS⟩ := large_class G a
  rw [Fintype.card_finset,Fintype.card_fin] at hS
  let V := G.filter fun y => a y = S
  refine ⟨V,Finset.filter_subset _ _,hS,?_⟩
  by_cases hV : V.Nonempty
  · obtain ⟨y,hy⟩ := hV
    obtain ⟨hyG,hyS⟩ := Finset.mem_filter.mp hy
    have hsmall : S.card ≤ h := by
      rw [← hyS]
      exact Finset.card_image_le.trans (hs y hyG)
    let U := Finset.univ.filter fun i => p i ∈ S
    have hu : U.card ≤ h*D := by
      have hu' : U.card ≤ (S ×ˢ (Finset.univ : Finset (Fin D))).card :=
        Finset.card_le_card_of_injOn φ
          (fun _ hi => Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hi).2,Finset.mem_univ _⟩)
          φ.injective.injOn
      rw [Finset.card_product,Finset.card_univ,Fintype.card_fin] at hu'
      exact hu'.trans (Nat.mul_le_mul_right _ hsmall)
    apply le_trans _ hu
    apply rank_supported
    intro i y hne
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rw [← (Finset.mem_filter.mp y.property).2]
    exact Finset.mem_image_of_mem _ ((mem_colSupport M i y.val).mpr hne)
  apply (Matrix.rank_le_card_width _).trans
  rw [Fintype.card_coe,Finset.not_nonempty_iff_eq_empty.mp hV,Finset.card_empty]
  exact Nat.zero_le _

/-- Choose the bucket width uniformly in the rank upper bound.
The zero-support case costs no buckets. -/
theorem bucket_rank (M : Matrix (Fin e) Y ℝ) (G : Finset Y)
    (hs : ∀ y ∈ G, (colSupport M y).card ≤ h) (he : e ≤ c*r)
    (hQ : 0 < Q) (hr : 2*Q*h ≤ r) :
    ∃ V : Finset Y, V ⊆ G ∧ G.card ≤ 2^(2*Q*h*c) * V.card ∧
      (M.submatrix id (Subtype.val : ↥V → Y)).rank ≤ r/Q := by
  by_cases hh : h = 0
  · refine ⟨G,Finset.Subset.refl _,by simp [hh],?_⟩
    apply le_trans (rank_supported _ (∅ : Finset (Fin e)) ?_)
    · exact Nat.zero_le _
    intro i y hne
    have hpos := Finset.card_pos.mpr ⟨i,(mem_colSupport M i y.val).mpr hne⟩
    exact ((hs _ y.property).not_gt (hh.trans_lt hpos)).elim
  let k := 2*Q*h
  let d := r/k + 1
  have hk : 0 < k := Nat.mul_pos (Nat.mul_pos (by decide) hQ) (Nat.pos_of_ne_zero hh)
  have hd : e ≤ k*c*d := by
    rw [Nat.mul_comm k c,Nat.mul_assoc]
    exact he.trans (Nat.mul_le_mul_left c (Nat.lt_mul_div_succ r hk).le)
  obtain ⟨V,hV,hc,hrank⟩ := bucket M G hs hd
  refine ⟨V,hV,hc,hrank.trans ((Nat.le_div_iff_mul_le hQ).mpr ?_)⟩
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 by decide)
  rw [show 2 * (h*d*Q) = k*d by unfold k; ac_rfl]
  unfold d
  rw [Nat.mul_add,Nat.mul_one,two_mul]
  exact Nat.add_le_add (Nat.mul_div_le _ _) hr

end LogRank.Sparse
