module

public import LogRank.ProjectedExpansion

/-!
On a stable table the projected growth estimates can be iterated
with unrelated multiplier spaces, even when the seed is arbitrary
inside the remaining degree budget.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank

open ProductGrowth Matrix Finset
variable {X Y ι : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool}
    {S : Space X} {H d a : ℕ}

def filtered (f : X → Y → Bool) (d : ℕ) : Space X :=
  Submodule.span ℝ (Set.range (features f d).col)

omit [Fintype X] [Fintype Y] in
theorem filtered_unit (f : X → Y → Bool) (d : ℕ) : 1 ≤ filtered f d := by
  apply Submodule.one_le.mpr
  exact Submodule.subset_span ⟨fun _ => none,funext fun x => features_one f d x⟩

open scoped Pointwise in
omit [Fintype X] [Fintype Y] in
theorem filtered_step (f : X → Y → Bool) (d : ℕ) :
    columns f * filtered f d ≤ filtered f (d+1) := by
  rw [columns,filtered,Submodule.span_mul_span]
  apply Submodule.span_mono
  rintro _ ⟨_,⟨y,rfl⟩,_,⟨w,rfl⟩,rfl⟩
  refine ⟨Fin.cons (some y) w,?_⟩
  funext x
  simp [Matrix.col_apply,features_apply,Fin.prod_univ_succ]

/-- This definition includes the projection and the seed as independent
choices. No low-dimensional parameterization of either one is assumed. -/
def Expanding (f : X → Y → Bool) (H : ℕ) : Prop :=
  ∀ U ≤ columns f, (bitMatrix f).rank + H ≤ H*dim U →
    ∀ S ≤ filtered f H, 0 < dim S → H*dim S < dim (U*S)

theorem Stable.expanding (hs : Stable f H a) (hr : 2 ≤ (bitMatrix f).rank)
    (hH : height (bitMatrix f).rank ≤ H) (ha : 518*H^6 ≤ a) :
    Expanding f H := by
  intro U hu hk S he hp
  exact hs.projected_expansion hr hH le_rfl ha ((height_pos _).trans_le hH)
    le_rfl hu hk hp he

omit [Fintype X] [Fintype Y] in
theorem filtered_prod (T : Finset ι) (U : ι → Space X)
    (hu : ∀ i ∈ T, U i ≤ columns f) (he : S ≤ filtered f d) :
    (∏ i ∈ T, U i)*S ≤ filtered f (d+T.card) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa
  | @insert i T hi ih =>
    rw [prod_insert hi,card_insert_of_notMem hi,← Nat.add_assoc,mul_assoc]
    exact (prod_le (hu i (mem_insert_self _ _))
      (ih fun j hj => hu j (mem_insert_of_mem hj))).trans (filtered_step _ _)

omit [Fintype X] [Fintype Y] in
theorem Expanding.mixed (h : Expanding f H) (hpos : 0 < H) (T : Finset ι) (U : ι → Space X)
    (hu : ∀ i ∈ T, U i ≤ columns f)
    (hd : ∀ i ∈ T, (bitMatrix f).rank + H ≤ H*dim (U i))
    (hs : S ≤ filtered f d) (hp : 0 < dim S) (hn : d+T.card ≤ H+1) :
    H^T.card*dim S ≤ dim ((∏ i ∈ T, U i)*S) ∧
      (T.Nonempty → H^T.card*dim S < dim ((∏ i ∈ T, U i)*S)) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    rw [card_insert_of_notMem hi] at hn ⊢
    have hu' : ∀ j ∈ T, U j ≤ columns f := fun j hj => hu j (mem_insert_of_mem hj)
    have hh := (ih hu' (fun j hj => hd j (mem_insert_of_mem hj)) (by omega)).1
    have hl := h _ (hu i (mem_insert_self _ _)) (hd i (mem_insert_self _ _)) _
      ((filtered_prod T U hu' hs).trans (features_span_mono f (by omega : d+T.card ≤ H)))
      ((Nat.mul_pos (pow_pos hpos T.card) hp).trans_le hh)
    rw [prod_insert hi,mul_assoc,pow_succ',Nat.mul_assoc]
    have hx := (Nat.mul_le_mul_left H hh).trans_lt hl
    exact ⟨hx.le,fun _ => hx⟩

end LogRank
