module

public import LogRank.ProductGrowth
public import LogRank.RowCodes

/-!
Freezing linear relations between function spaces. If the multiplication
map has a substantial kernel, there is a nonzero seed function on whose
entire support the specialized equations have large rank.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank.Relations

open ProductGrowth Module Matrix Finset

variable {X : Type} [Fintype X] {r g : ℕ}

theorem expand (S : Space X) (w : S) (x : X) :
    ∑ i, (finBasis ℝ S).repr w i * ((finBasis ℝ S) i).val x = w.val x := by
  have h := congrArg (fun v : S => v.val x) ((finBasis ℝ S).sum_repr w)
  simpa only [Submodule.coe_sum,Submodule.coe_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using h

/-- A separating set for a function space may be thinned down to
at most the dimension of the space. -/
theorem detect (S : Space X) (T : Finset X)
    (ht : ∀ w : S, (∀ x ∈ T, w.val x = 0) → w = 0) :
    ∃ n ≤ dim S, ∃ c : Fin n → ↥T, ∀ w : S, (∀ i, w.val (c i).val = 0) → w = 0 := by
  let M := Matrix.of fun (w : S) (x : ↥T) => w.val x.val
  let A := Matrix.of fun (w : S) i => (finBasis ℝ S).repr w i
  let B := Matrix.of fun i (x : ↥T) => ((finBasis ℝ S) i).val x.val
  have he : M = A * B := by ext w x; exact (expand S w x.val).symm
  have hr : M.rank ≤ dim S := by
    rw [he]
    exact (rank_mul_le_left _ _).trans (A.rank_le_card_width.trans (Fintype.card_fin _).le)
  obtain ⟨c,hc⟩ := matrix_row_separator M
  refine ⟨M.rank,hr,c,fun w hw => ht w ?_⟩
  intro x hx
  exact congrFun ((hc w 0).mpr hw) ⟨x,hx⟩

/-- Every vector in this domain gives a candidate identity with
coefficients in S and r fixed multipliers. -/
def productMap (v : Fin r → X → ℝ) (S : Space X) : (Fin r → S) →ₗ[ℝ] (X → ℝ) where
  toFun w := ∑ i, v i * (w i).val
  map_add' w z := by simp only [Pi.add_apply,Submodule.coe_add,mul_add,sum_add_distrib]
  map_smul' a w := by
    simp only [RingHom.id_apply,Pi.smul_apply,Submodule.coe_smul,mul_smul_comm,smul_sum]

abbrev Kernel (v : Fin r → X → ℝ) (S : Space X) := LinearMap.ker (productMap v S)

def atPoint (v : Fin r → X → ℝ) (S : Space X) (x : X) :
    Kernel v S →ₗ[ℝ] (Fin r → ℝ) where
  toFun w i := (w.val i).val x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem dimension (v : Fin r → X → ℝ) (S V : Space X) (hv : ∀ i, v i ∈ V) :
    r*dim S ≤ dim (V*S) + finrank ℝ (Kernel v S) := by
  have hsub : LinearMap.range (productMap v S) ≤ V*S := by
    rintro _ ⟨w,rfl⟩
    change ∑ i, v i * (w i).val ∈ V*S
    exact Submodule.sum_mem _ fun i _ => Submodule.mul_mem_mul (hv i) (w i).property
  have h := (productMap v S).finrank_range_add_finrank_ker
  rw [finrank_pi_fintype,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h
  exact h.symm.trans_le (Nat.add_le_add_right (Submodule.finrank_mono hsub) _)

theorem joint_bound (v : Fin r → X → ℝ) (S : Space X) {n : ℕ} (c : Fin n → X)
    (hdet : ∀ w : S, (∀ i, w.val (c i) = 0) → w = 0) :
    finrank ℝ (Kernel v S) ≤ ∑ i, finrank ℝ (LinearMap.range (atPoint v S (c i))) := by
  let L := LinearMap.pi fun i => (atPoint v S (c i)).rangeRestrict
  have hi : Function.Injective L := by
    intro a b hab
    apply Subtype.ext
    funext j
    refine sub_eq_zero.mp (hdet (a.val j - b.val j) (fun i => ?_))
    change (a.val j).val (c i) - (b.val j).val (c i) = 0
    exact sub_eq_zero.mpr (congrFun (congrArg Subtype.val (congrFun hab i)) j)
  have h := LinearMap.finrank_le_finrank_of_injective hi
  rwa [finrank_pi_fintype] at h

theorem specialize (v : Fin r → X → ℝ) (S : Space X) (hs : 0 < dim S)
    (hh : r * dim S ≤ g * finrank ℝ (Kernel v S)) :
    ∃ w : S, w ≠ 0 ∧ ∀ x, w.val x ≠ 0 →
      r ≤ g * finrank ℝ (LinearMap.range (atPoint v S x)) := by
  classical
  let T := univ.filter fun x => g * finrank ℝ (LinearMap.range (atPoint v S x)) < r
  by_contra! h
  have hT (w : S) (hw : ∀ x ∈ T, w.val x = 0) : w = 0 := by
    by_contra hn
    obtain ⟨x,hx,hb⟩ := h w hn
    exact hx (hw x (mem_filter.mpr ⟨mem_univ _,hb⟩))
  obtain ⟨n,hn,c,hc⟩ := detect S T hT
  have hn' : 0 < n := by
    by_contra! h0
    have he (w : S) : w = 0 := hc w fun i => (Nat.not_lt_zero _ (i.isLt.trans_le h0)).elim
    have : Subsingleton S := ⟨fun u w => (he u).trans (he w).symm⟩
    exact hs.ne' (Module.finrank_zero_of_subsingleton)
  have hb := hh.trans (Nat.mul_le_mul_left _ (joint_bound v S (fun i => (c i).val) hc))
  rw [mul_sum] at hb
  have : Nonempty (Fin n) := ⟨⟨0,hn'⟩⟩
  have hl := sum_lt_sum_of_nonempty (s := univ) (g := fun _ : Fin n => r)
    univ_nonempty (fun i _ => (mem_filter.mp (c i).property).2)
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,Nat.mul_comm n] at hl
  exact hl.not_ge ((Nat.mul_le_mul_left _ hn).trans hb)

end LogRank.Relations
