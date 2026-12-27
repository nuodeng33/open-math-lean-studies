module

public import LogRank.SymmetricBalance

/-!
A support bound for the whole degree-d space, including arbitrary
linear combinations of products. A tensor calculation on individual
basis words would not by itself preserve this bound.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Unified

open ProductGrowth Matrix Finset Dilute
variable {X Y T Z : Type} [Fintype X] [Fintype Y] [Fintype T] [Fintype Z]
    {f : X → Y → Bool} {g : T → Z → Bool} {d n m h a : ℕ}

def Spread (f : X → Y → Bool) (d n : ℕ) : Prop :=
  ∀ w ∈ filtered f d, w ≠ 0 → Fintype.card X ≤ (supp w).card * 2^n

theorem from_stability (hs : Stable f d a) (ha : 0 < a)
    (hh : height (bitMatrix f).rank ≤ h) : Spread f d (h*d) := by
  intro w hw hz
  have hx : ∃ x, w x ≠ 0 := by
    by_contra! hh
    exact hz (funext hh)
  have he : Exposes (features f d) univ (supp w) := by
    obtain ⟨x,hx⟩ := hx
    exact ⟨w,hw,⟨x,mem_univ _,hx⟩,fun y _ hy => (mem_supp w y).mpr hy⟩
  have ht : (bitMatrix f).rank+1 ≤ 2^h :=
    (lt_two_height _).trans_le (Nat.pow_le_pow_right (by decide) hh)
  rw [pow_mul]
  exact (hs.exposed ha he).trans
    (Nat.mul_le_mul_left _ ((features_rank f d).trans (Nat.pow_le_pow_left ht d)))

omit [Fintype Y] in
theorem Spread.weaken (hs : Spread f d n) (he : n ≤ m) : Spread f d m :=
  fun w hw hz => (hs w hw hz).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) he))

omit [Fintype X] [Fintype Y] [Fintype T] [Fintype Z] in
theorem restriction (l : T → X) (hc : pull l (columns f) ≤ columns g)
    (d : ℕ) : pull l (filtered f d) ≤ filtered g d := by
  have he (i : ℕ) (w : Fin i → Option Y) : (fun x => features f i (l x) w) ∈ filtered g i := by
    induction i with
    | zero =>
      rw [show (fun x => features f 0 (l x) w) = (1 : T → ℝ) by funext; simp]
      exact Submodule.one_le.mp (filtered_unit _ _)
    | succ i ih =>
      let v := fun j => w (Fin.succ j)
      cases hy : w 0 with
      | none =>
        rw [show (fun x => features f (i+1) (l x) w) =
            (fun x => features f i (l x) v) by
          funext x; simp [features_apply,Fin.prod_univ_succ,v,hy]]
        exact (features_span_mono g (Nat.le_succ _)) (ih v)
      | some y =>
        let z := fun x => bitMatrix f (l x) y
        have hz : z ∈ columns g :=
          hc ⟨(bitMatrix f).col y,Submodule.subset_span (Set.mem_range_self y),rfl⟩
        rw [show (fun x => features f (i+1) (l x) w) =
            z * (fun x => features f i (l x) v) by
          funext x; simp [features_apply,Fin.prod_univ_succ,v,hy,z]]
        exact filtered_step g i (Submodule.mul_mem_mul hz (ih v))
  rw [pull,filtered,Submodule.map_span,← Set.range_comp]
  apply Submodule.span_le.mpr
  rintro _ ⟨w,rfl⟩
  exact he d w

omit [Fintype X] [Fintype Y] [Fintype T] [Fintype Z] in
theorem restriction_of_columns (l : T → X) (hc : ∀ y, (fun t => bitMatrix f (l t) y) ∈ columns g)
    (d : ℕ) {w : X → ℝ} (hw : w ∈ filtered f d) : (fun t => w (l t)) ∈ filtered g d := by
  apply restriction (f := f) l _ d (show (fun t => w (l t)) ∈ pull l (filtered f d)
    from ⟨w,hw,rfl⟩)
  rw [pull_columns]
  apply Submodule.span_le.mpr
  rintro _ ⟨y,rfl⟩
  exact hc y

end LogRank.Unified
