module

public import LogRank.SupportTransfer

/-! Minimum relative support multiplies even when the polynomial
on a product table is not a product of two polynomials. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Unified

open ProductGrowth Dilute Finset Matrix
variable {X Y T Z : Type} [Fintype X] [Fintype Y] [Fintype T] [Fintype Z]
    {f : X → Y → Bool} {g : T → Z → Bool} {d n m : ℕ}

omit [Fintype Y] [Fintype Z] in
theorem Spread.product (hs : Spread f d n) (ht : Spread g d m) :
    Spread (table f g) d (n+m) := by
  classical
  intro w hw hz
  obtain ⟨⟨x₀,t₀⟩,h₀⟩ : ∃ p, w p ≠ 0 := by
    by_contra! h
    exact hz (funext h)
  let u := fun x => w (x,t₀)
  have hu : u ∈ filtered f d := by
    apply restriction_of_columns (fun x => (x,t₀)) _ d hw
    rintro ⟨y,z⟩
    have hy : (bitMatrix f).col y ∈ columns f :=
      Submodule.subset_span (Set.mem_range_self y)
    convert (columns f).smul_mem (bitMatrix g t₀ z) hy using 1
    funext x
    rw [entry]
    exact mul_comm _ _
  have hx := hs _ hu (fun h => h₀ (congrFun h x₀))
  let v := fun x t => w (x,t)
  have hv (x) : v x ∈ filtered g d := by
    apply restriction_of_columns (fun t => (x,t)) _ d hw
    rintro ⟨y,z⟩
    have hh : (bitMatrix g).col z ∈ columns g :=
      Submodule.subset_span (Set.mem_range_self z)
    convert (columns g).smul_mem (bitMatrix f x y) hh using 1
    funext t
    exact entry _ _ _ _
  have hl (x) (ha : x ∈ supp u) : Fintype.card T ≤ (supp (v x)).card * 2^m :=
    ht _ (hv x) (fun hn => (mem_supp _ _).mp ha (congrFun hn t₀))
  have he : ∑ x, (supp (v x)).card = (supp w).card := by
    have eq (x) : supp (v x) = univ.filter (fun t => (x,t) ∈ supp w) := by
      ext t
      simp only [mem_supp,mem_filter,mem_univ,true_and,v]
    simp_rw [eq]
    exact Sample.sum_sections _
  have hh : (supp u).card * Fintype.card T ≤ (supp w).card * 2^m := by
    have hh := sum_le_sum hl
    rw [sum_const,smul_eq_mul,← sum_mul] at hh
    rw [← he]
    exact hh.trans (Nat.mul_le_mul_right _ (sum_le_sum_of_subset (subset_univ _)))
  rw [Fintype.card_prod,pow_add]
  exact (Nat.mul_le_mul_right _ hx).trans (by
    rw [Nat.mul_right_comm]
    exact (Nat.mul_le_mul_right _ hh).trans_eq (by ac_rfl))

omit [Fintype Y] [Fintype Z] in
theorem Spread.same {g : X → Z → Bool} (h : Spread f d n)
    (he : columns g ≤ columns f) : Spread g d n := by
  have hx : pull id (columns g) ≤ columns f := by simpa only [pull_columns,id_eq] using he
  exact fun w hw hz => h _ (restriction id hx d (show w ∈ pull id (filtered g d) from
    ⟨w,hw,rfl⟩)) hz

theorem Spread.mirror (hx : Spread f d n) (hy : Spread (Function.swap f) d m) :
    Spread (Dilute.mirror f) d (n+m) :=
  (hx.product hy).same (columns_mirror f).le

end LogRank.Unified
