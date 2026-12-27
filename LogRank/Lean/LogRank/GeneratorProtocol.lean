module

public import LogRank.FiniteGrowth

/-!
Apply the finite count to one representative of every distinct
Boolean row. The generator does not have to consist of actual
columns, and the original table may be rectangular.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BinaryGrowth

open ProductGrowth Paired Matrix

variable {X Y : Type} [Fintype X] [Fintype Y] {V P : Space X}
    {f : X → Y → Bool}

omit [Fintype X] [Fintype Y] in
theorem propagate (h₁ : 1 ≤ V) (he : V*V ≤ (1 ⊔ P)*V) (i : ℕ) :
    V^i ≤ (1 ⊔ P)^i * V := by
  induction i with
  | zero => rwa [pow_zero,pow_zero,one_mul]
  | succ i ih =>
    rw [pow_succ,pow_succ (1 ⊔ P)]
    apply (prod_le ih (le_refl V)).trans
    rw [mul_assoc,mul_assoc]
    exact prod_le le_rfl he

omit [Fintype X] [Fintype Y] in
theorem representatives (h₁ : 1 ≤ V) (hc : columns f ≤ V)
    (l : Set.range f → X) (hl : ∀ z, f (l z) = z.val) :
    Binary (pull l V) := by
  intro x x' h
  obtain ⟨y,hy⟩ : ∃ y, f (l x) y ≠ f (l x') y := by
    by_contra! he
    apply h
    apply Subtype.ext
    rw [← hl,← hl]
    exact funext he
  let u := (bitMatrix f).col y
  have hu : u ∈ V := hc (Submodule.subset_span (Set.mem_range_self y))
  have ha (z) : u z = 0 ∨ u z = 1 := RealMenu.binary f z y
  have hh : u (l x) ≠ u (l x') := by
    change bitMatrix f (l x) y ≠ bitMatrix f (l x') y
    rw [bitMatrix_apply,bitMatrix_apply]
    cases hv : f (l x) y <;> cases hv' : f (l x') y <;> simp [hv,hv'] at hy ⊢
  rcases ha (l x) with he|he
  · exact ⟨u ∘ l,⟨u,hu,rfl⟩,he,(ha _).resolve_left (fun ht => hh (he.trans ht.symm)),
      fun z => ha _⟩
  have hb := (ha (l x')).resolve_right (fun ht => hh (he.trans ht.symm))
  refine ⟨(1-u) ∘ l,⟨_,V.sub_mem (Submodule.one_le.mp h₁) hu,rfl⟩,
    by simp [he],by simp [hb],fun z => ?_⟩
  rcases ha (l z) with h|h <;> simp [h]

theorem count (h₁ : 1 ≤ V) (hc : columns f ≤ V) (he : V*V ≤ (1 ⊔ P)*V) :
    Fintype.card (Set.range f) ≤ (2^(1+dim P)*dim V)^2 := by
  classical
  let l (z : Set.range f) := z.property.choose
  have hl (z) : f (l z) = z.val := z.property.choose_spec
  have ht (i : ℕ) : pull l V ^ i ≤ (1 ⊔ pull l P)^i * pull l V := by
    have h := pull_le (l := l) (propagate h₁ he i)
    rwa [pull_mul,pull_pow,pull_pow,pull_sup,pull_one] at h
  have hh := point_bound (representatives h₁ hc _ hl) ((pull_one _).ge.trans (pull_le h₁)) ht
  exact hh.trans (Nat.pow_le_pow_left (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left (dim_pull l P) _)) (dim_pull l V)) _)

theorem bits (h₁ : 1 ≤ V) (hc : columns f ≤ V) (he : V*V ≤ (1 ⊔ P)*V) :
    Computes f (2*(1+dim P+height (dim V))+1) := by
  apply computes_row_count
  apply (count h₁ hc he).trans
  rw [Nat.mul_comm 2,pow_mul,pow_add (2:ℕ) (1+dim P) (height (dim V))]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (lt_two_height _).le) _

end LogRank.BinaryGrowth
