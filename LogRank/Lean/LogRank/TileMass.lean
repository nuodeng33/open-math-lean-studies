module

public import LogRank.StableDrop

/-! Use the full objective in the stable rectangle comparison, so a
single rank-one tile cannot conceal large feature ranks. -/

@[expose] public section
set_option autoImplicit false

namespace LogRank
open Finset

variable {X Y : Type} {f : X → Y → Bool} {a d s k : ℕ}

private theorem mass_fiber {Z : Type} [Fintype Z] [Nonempty Z] {I : Type} [Fintype I]
    (g : Z → I) :
    ∃ z : I, ∃ A : Finset Z, (∀ x ∈ A, g x = z) ∧
      Fintype.card Z ≤ A.card * Fintype.card I := by
  classical
  let D (z : I) := univ.filter fun x => g x = z
  obtain ⟨z,_,hz⟩ := (univ.image g).exists_max_image (fun i => (D i).card)
    (univ_nonempty.image _)
  refine ⟨z,D z,fun _ h => (mem_filter.mp h).2,?_⟩
  rw [← card_univ]
  exact (Finset.card_le_mul_card_image _ _ hz).trans
    (Nat.mul_le_mul_left _ (card_le_univ _))

theorem rank_block_mono [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (f : X → Y → Bool) :
    ∃ (U : Finset X) (V : Finset Y) (b : Bool),
      (∀ x ∈ U, ∀ y ∈ V, f x y = b) ∧
      Fintype.card X * Fintype.card Y ≤ U.card * V.card * 2 ^ ((bitMatrix f).rank+1) := by
  obtain ⟨w,U,hu,hs⟩ := mass_fiber (Set.rangeFactorization f)
  obtain ⟨b,V,hv,ht⟩ := mass_fiber w.val
  refine ⟨U,V,b,fun x hx y hy => ?_,?_⟩
  · exact (congrFun (congrArg Subtype.val (hu x hx)) y).trans (hv y hy)
  · rw [Fintype.card_bool] at ht
    rw [pow_succ, mul_mul_mul_comm]
    exact Nat.mul_le_mul (hs.trans (Nat.mul_le_mul_left _ (row_card f))) ht

theorem features_constant [Fintype Y] (d : ℕ) {b : Bool} (h : ∀ x y, f x y = b) :
    (features f d).rank ≤ 1 := by
  let v (w : Fin d → Option Y) : ℝ :=
    ∏ i, (w i).elim (1 : ℝ) (fun _ => if b then 1 else 0)
  have eq : features f d = Matrix.vecMulVec (fun _ : X => (1 : ℝ)) v := by
    ext x w
    simp only [features_apply,Matrix.vecMulVec_apply,one_mul, v]
    apply Finset.prod_congr rfl
    intro i _
    cases w i <;> simp [h]
  rw [eq]
  exact Matrix.rank_vecMulVec_le _ _

theorem stableCost_constant [Fintype X] [Fintype Y] (d : ℕ)
    {b : Bool} (h : ∀ x y, f x y = b) : stableCost f d ≤ 1 := by
  have hr : stableRank f ≤ 1 := max_le le_rfl
    (rank_constant _ (b := if b then 1 else 0) (by intro x y; simp [h]))
  simpa only [stableCost,one_mul] using Nat.mul_le_mul hr
    (Nat.mul_le_mul (features_constant d h)
      (features_constant (f := Function.swap f) d (fun y x => h x y)))

variable [Fintype X] [Fintype Y]

theorem Stable.mono_size (h : Stable f d a) (U : Finset X) (V : Finset Y)
    {b : Bool} (he : ∀ x ∈ U, ∀ y ∈ V, f x y = b) :
    U.card * V.card * (stableCost f d)^a ≤ Fintype.card X * Fintype.card Y := by
  have hc := stableCost_constant (f := block f U V) (b := b) d
    (fun x y => he _ x.property _ y.property)
  apply (h.optimal U V).trans
  simpa using Nat.mul_le_mul_left (Fintype.card X * Fintype.card Y) (Nat.pow_le_pow_left hc a)

theorem Stable.tile_size (h : Stable f d a) (S : Finset X) (T : Finset Y)
    (hr : (bitMatrix (block f S T)).rank ≤ s) :
    S.card * T.card * (stableCost f d)^a ≤
      Fintype.card X * Fintype.card Y * 2 ^ (s+1) := by
  by_cases hs : S.Nonempty
  · by_cases ht : T.Nonempty
    · let _ := hs.to_subtype
      let _ := ht.to_subtype
      obtain ⟨U,V,b,hm,hc⟩ := rank_block_mono (block f S T)
      rw [Fintype.card_coe,Fintype.card_coe] at hc
      have hm' := h.mono_size (ambient U) (ambient V) (b := b) (by
        intro x hx y hy
        obtain ⟨u,hu,rfl⟩ := mem_ambient.mp hx
        obtain ⟨v,hv,rfl⟩ := mem_ambient.mp hy
        exact hm _ hu _ hv)
      simp only [ambient,Finset.card_map] at hm'
      apply (Nat.mul_le_mul_right _ hc).trans
      rw [Nat.mul_right_comm]
      exact Nat.mul_le_mul hm' (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ hr))
    · simp [Finset.not_nonempty_iff_eq_empty.mp ht]
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs]

theorem Stable.tile_sum {U : Finset X} {V : Finset Y} (h : Stable f d a)
    (ht : Tiles f U V s k) :
    U.card * V.card * (stableCost f d)^a ≤
      k * (Fintype.card X * Fintype.card Y * 2 ^ (s+1)) := by
  classical
  obtain ⟨I,inst,hI,L,R,hcov,hr⟩ := ht
  let C (i : I) := L i ×ˢ R i
  have hc : U ×ˢ V ⊆ Finset.univ.biUnion C := by
    intro p hp
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hp
    obtain ⟨i,hx,hy⟩ := hcov _ hx _ hy
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_product.mpr ⟨hx,hy⟩⟩
  have h₁ := (card_le_card hc).trans card_biUnion_le
  rw [card_product] at h₁
  apply (Nat.mul_le_mul_right _ h₁).trans
  rw [Finset.sum_mul]
  simp only [C,card_product]
  apply (Finset.sum_le_sum (fun i _ => h.tile_size (L i) (R i) (hr i))).trans
  rw [sum_const,card_univ,smul_eq_mul]
  exact Nat.mul_le_mul_right _ hI

end LogRank
