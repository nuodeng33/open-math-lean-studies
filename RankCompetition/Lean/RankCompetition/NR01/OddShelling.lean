module

public import RankCompetition.NR01.OddPivot

/-!
# Face intervals from linear optimization

For a translated generic orthant slice with no nonzero recession direction,
the subsets of active labels are partitioned into Boolean intervals at the
vertices. Reversing the objective complements the lower endpoints.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module
namespace RankCompetition.NR01.Odd.Slice

variable {I : Type*} [Fintype I] {W : Submodule ℝ (I → ℝ)} {b : I → ℝ}

def NoRay (W : Submodule ℝ (I → ℝ)) : Prop :=
  ∀ u ∈ W, (∀ i, 0 ≤ u i) → u = 0

def Directions (D : Points W b → I → I → ℝ) : Prop :=
  ∀ x, ∀ i ∈ active x.val, D x i ∈ W ∧ D x i i = 1 ∧
    ∀ j ∈ active x.val, j ≠ i → D x i j = 0

theorem directions_of_basis (hg : ∀ x : Points W b, BasisSet W (active x.val)) :
    ∃ D : Points W b → I → I → ℝ, Directions D := by
  classical
  have he (x : Points W b) (i : I) : ∃ u ∈ W, ∀ j ∈ active x.val,
      u j = if j = i then 1 else 0 := by
    obtain ⟨u, hu⟩ := (hg x).2 (fun j => if j.val = i then 1 else 0)
    exact ⟨u.val, u.property, fun j hj => congrFun hu ⟨j, hj⟩⟩
  choose D hD hcoord using he
  refine ⟨D, fun x i hi =>
    ⟨hD x i, by simpa using hcoord x i i hi, ?_⟩⟩
  exact fun j hj ne => by simpa [ne] using hcoord x i j hj

theorem Generic.directions (hg : Generic W b) :
    ∃ D : Points W b → I → I → ℝ, Directions D :=
  directions_of_basis fun x => hg.basis x.property

variable {D : Points W b → I → I → ℝ}

theorem Directions.pivot (hd : Directions D) (hW : NoRay W) (x : Points W b)
    {i : I} (hi : i ∈ active x.val) :
    ∃ y : Points W b, ∃ t : ℝ, 0 < t ∧ y.val = x.val + t • D x i ∧
      i ∉ active y.val ∧ (∀ j ∈ active x.val, j ≠ i → j ∈ active y.val) ∧
      ∃ j ∈ active y.val, j ∉ active x.val := by
  obtain ⟨hu, he, hz⟩ := hd x i hi
  have hdir : ∀ j ∈ Finset.univ, x.val j = 0 → 0 ≤ D x i j := by
    intro j _ hj
    by_cases h : j = i
    · subst j
      exact he.ge.trans' zero_le_one
    · exact (hz j (mem_active.mpr hj) h).ge
  have hneg : ∃ j ∈ Finset.univ, D x i j < 0 := by
    by_contra! h
    have e := hW _ hu fun j => h j (Finset.mem_univ j)
    rw [e] at he
    exact zero_ne_one he
  obtain ⟨t, ht, hy, j, _, hjx, hjd, hjy⟩ :=
    step (fun k _ => x.property.1.2 k) hdir hneg
  let y := x.val + t • D x i
  have hyW : y - b ∈ W := by
    unfold y
    rw [add_sub_right_comm]
    exact W.add_mem x.property.1.1 (W.smul_mem _ hu)
  have hkeep : ∀ k ∈ active x.val, k ≠ i → k ∈ active y := by
    intro k hk hki
    simp [y, mem_active.mp hk, hz k hk hki]
  have hdet : Determines W (active y) := by
    intro z hzw hzero
    have eq : z = z i • D x i := by
      apply sub_eq_zero.mp
      refine x.property.2 _ (W.sub_mem hzw (W.smul_mem _ hu)) ?_
      intro k hk
      by_cases hki : k = i
      · subst k
        simp [he]
      · simp [hz k hk hki, hzero k (hkeep k hk hki)]
    have h₀ := hzero j (mem_active.mpr hjy)
    have hzi : z i = 0 := (mul_eq_zero.mp ((congrFun eq j).symm.trans h₀)).resolve_right hjd.ne
    simpa [hzi] using eq
  have hi' : i ∉ active y := by simp [y, mem_active.mp hi, he, ht.ne']
  exact ⟨⟨y, ⟨hyW, fun k => hy k (Finset.mem_univ k)⟩, hdet⟩,
    t, ht, rfl, hi', hkeep, j, mem_active.mpr hjy, fun h => hjx.ne' (mem_active.mp h)⟩

theorem Directions.decompose (hd : Directions D) (x y : Points W b) :
    y.val - x.val = ∑ i ∈ active x.val, y.val i • D x i := by
  apply sub_eq_zero.mp
  refine x.property.2 _ (W.sub_mem (diff_mem y.property.1.1 x.property.1.1)
    (W.sum_mem fun i hi => W.smul_mem _ (hd x i hi).1)) ?_
  intro j hj
  rw [Pi.sub_apply, Finset.sum_apply, Finset.sum_eq_single_of_mem j hj]
  · simp [mem_active.mp hj, (hd x j hj).2.1]
  · intro i hi ne
    simp [(hd x i hi).2.2 j hj ne.symm]

def weight (u : I → ℝ) : (I → ℝ) →ₗ[ℝ] ℝ :=
  ∑ i, u i • (LinearMap.proj i : (I → ℝ) →ₗ[ℝ] ℝ)

theorem weight_apply (u v : I → ℝ) : weight u v = ∑ i, u i * v i := by
  simp [weight, LinearMap.sum_apply]

def Good (D : Points W b → I → I → ℝ) (f : (I → ℝ) →ₗ[ℝ] ℝ) : Prop :=
  ∀ x, ∀ i ∈ active x.val, f (D x i) ≠ 0

theorem Directions.objective (hd : Directions D) :
    ∃ f : (I → ℝ) →ₗ[ℝ] ℝ, Good D f := by
  classical
  let U := Σ x : Points W b, ↥(active x.val)
  let K (j : U) := (weight (D j.1 j.2.val)).ker
  have hp (j : U) : K j ≠ ⊤ := by
    intro he
    have h := Submodule.eq_top_iff'.mp he (Pi.single j.2.val 1)
    change weight (D j.1 j.2.val) (Pi.single j.2.val 1) = 0 at h
    simp [weight_apply, Pi.single_apply, (hd j.1 j.2.val j.2.property).2.1] at h
  have h : Dense (⋂ j : U, (↑(K j) : Set (I → ℝ))ᶜ) :=
    dense_iInter_of_isOpen (fun j => (K j).isClosed_of_finiteDimensional.isOpen_compl)
      (fun j => dense_outside (hp j))
  obtain ⟨u, hu⟩ := h.nonempty
  refine ⟨weight u, ?_⟩
  intro x i hi
  have he := Set.mem_iInter.mp hu (⟨x, ⟨i, hi⟩⟩ : U)
  change weight (D x i) u ≠ 0 at he
  simpa [weight_apply, mul_comm] using he

variable {f : (I → ℝ) →ₗ[ℝ] ℝ}

def incoming (D : Points W b → I → I → ℝ) (f : (I → ℝ) →ₗ[ℝ] ℝ)
    (x : Points W b) : Finset I :=
  (active x.val).filter fun i => 0 < f (D x i)

theorem Good.neg (hg : Good D f) : Good D (-f) :=
  fun x i hi => by simp [hg x i hi]

theorem Good.complement (hg : Good D f) (x : Points W b) :
    (incoming D f x).card + (incoming D (-f) x).card = (active x.val).card := by
  have e : incoming D (-f) x = (active x.val).filter fun i => ¬0 < f (D x i) := by
    apply Finset.filter_congr
    intro i hi
    simp only [LinearMap.neg_apply, neg_pos, not_lt]
    exact (lt_iff_le_and_ne).trans (and_iff_left (hg x i hi))
  rw [e]
  exact Finset.card_filter_add_card_filter_not _

theorem Directions.lt_of_incoming (hd : Directions D) (hg : Good D f)
    {x y : Points W b} (hne : x ≠ y) (hs : incoming D f x ⊆ active y.val) :
    f y.val < f x.val := by
  have hmiss : ∃ i ∈ active x.val, i ∉ active y.val := by
    by_contra! h
    exact hne (Subtype.ext (x.property.unique y.property.1.1 fun i => h i))
  have aux (i : I) (hi : i ∈ active x.val) (h : i ∉ active y.val) : f (D x i) < 0 :=
    lt_of_le_of_ne (not_lt.mp fun e => h (hs (Finset.mem_filter.mpr ⟨hi,e⟩))) (hg x i hi)
  rw [← sub_neg, ← map_sub, hd.decompose x y, map_sum]
  apply Finset.sum_neg'
  · intro i hi
    rw [map_smul, smul_eq_mul]
    by_cases h : i ∈ active y.val
    · simp [mem_active.mp h]
    exact mul_nonpos_of_nonneg_of_nonpos (y.property.1.2 i) (aux i hi h).le
  · obtain ⟨i, hi, h⟩ := hmiss
    refine ⟨i, hi, ?_⟩
    rw [map_smul, smul_eq_mul]
    exact mul_neg_of_pos_of_neg
      ((y.property.1.2 i).lt_of_ne fun e => h (mem_active.mpr e.symm)) (aux i hi h)

theorem Directions.partition (hd : Directions D) (hg : Good D f) (hW : NoRay W)
    (S : Finset I) (hs : ∃ x : Points W b, S ⊆ active x.val) :
    ∃! x : Points W b, incoming D f x ⊆ S ∧ S ⊆ active x.val := by
  classical
  let options := Finset.univ.filter fun x : Points W b => S ⊆ active x.val
  have ho : options.Nonempty := by
    obtain ⟨x, hx⟩ := hs
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
  obtain ⟨x, hx, hmax⟩ := options.exists_max_image (fun x => f x.val) ho
  have hxs := (Finset.mem_filter.mp hx).2
  have hi : incoming D f x ⊆ S := by
    intro i he
    obtain ⟨hxi, hf⟩ := Finset.mem_filter.mp he
    by_contra hn
    obtain ⟨y, t, ht, hy, _, hkeep, _⟩ := hd.pivot hW x hxi
    have hys : S ⊆ active y.val :=
      fun j hj => hkeep j (hxs hj) (fun h => hn (h ▸ hj))
    have hle := hmax y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hys⟩)
    rw [hy, map_add, map_smul, smul_eq_mul] at hle
    exact (lt_add_of_pos_right _ (mul_pos ht hf)).not_ge hle
  refine ⟨x, ⟨hi, hxs⟩, ?_⟩
  intro y hy
  by_contra ne
  exact (hd.lt_of_incoming hg ne (hy.1.trans hxs)).asymm
    (hd.lt_of_incoming hg (Ne.symm ne) (hi.trans hy.2))

end RankCompetition.NR01.Odd.Slice
