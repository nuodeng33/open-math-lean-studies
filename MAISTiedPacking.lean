module

public import MAISTiedSingleton
public import MAISPairCompare

@[expose] public section

/-! Localization forces an actual bijection between the input coordinates
and the signed row slots, not merely an upper bound on block sizes. -/
open Set MeasureTheory
open scoped BigOperators
namespace MAIS.AlignmentFrontier.Tied.Pair
noncomputable section
variable {s : ℝ} {m n : ℕ} {W : Mat m n} {b : Fin m → ℝ}

abbrev Layout (m n : ℕ) := (Fin n ⊕ Fin n) ≃ Fin m

structure Grouped (W : Mat m n) (c : Layout m n) : Prop where
  left : ∀ j, Owns W j (c (.inl j))
  right : ∀ j, Owns W j (c (.inr j))

def pairAt (W : Mat m n) (b : Fin m → ℝ) (c : Layout m n) (j : Fin n) : Block :=
  ⟨W j (c (.inl j)), -W j (c (.inr j)), b (c (.inl j)), b (c (.inr j))⟩

theorem packing (hn : 0 < n) (hm : m = 2*n) (h : High m n s) (hW : Sparse W)
    (hL : loss s W b ≤ n*(1-s)^2/3) :
    ∃ c : Layout m n, Grouped W c ∧ ∀ j, (pairAt W b c j).Good := by
  classical
  choose f hf using fun i => owns_exists hn hW i
  let τ : Fin m → Fin n ⊕ Fin n := fun i =>
    if 0 ≤ W (f i) i then .inl (f i) else .inr (f i)
  have hτ : Function.Injective τ := by
    intro i j he
    by_contra hij
    unfold τ at he
    split at he <;> rename_i hi <;> split at he <;> rename_i hj
    · have he' := Sum.inl.inj he
      rw [← he'] at hj
      have h₁ := avoid h hL (hf i) (Ne.symm hij)
      have h₂ := avoid h hL (hf j) hij
      rw [← he'] at h₂
      rcases le_total (W (f i) i) (W (f i) j) with ht|ht
      · nlinarith only [h₁,mul_le_mul_of_nonneg_left ht hi]
      · nlinarith only [h₂,mul_le_mul_of_nonneg_left ht hj]
    · cases he
    · cases he
    · have he' := Sum.inr.inj he
      rw [← he'] at hj
      have h₁ := avoid h hL (hf i) (Ne.symm hij)
      have h₂ := avoid h hL (hf j) hij
      rw [← he'] at h₂
      rcases le_total (W (f i) i) (W (f i) j) with ht|ht
      · nlinarith only [h₂,mul_le_mul_of_nonpos_left ht (le_of_not_ge hj)]
      · nlinarith only [h₁,mul_le_mul_of_nonpos_left ht (le_of_not_ge hi)]
  have hbij : Function.Bijective τ := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hτ,by simp [Fintype.card_sum,hm,two_mul]⟩
  let c : Layout m n := (Equiv.ofBijective τ hbij).symm
  have hleft (j : Fin n) : Owns W j (c (.inl j)) ∧ 0 ≤ W j (c (.inl j)) := by
    have he : τ (c (.inl j)) = .inl j := (Equiv.ofBijective τ hbij).apply_symm_apply _
    unfold τ at he
    split at he
    · rename_i hx
      have hj := Sum.inl.inj he
      rw [hj] at hx
      have ho := hf (c (.inl j))
      rw [hj] at ho
      exact ⟨ho,hx⟩
    · cases he
  have hright (j : Fin n) : Owns W j (c (.inr j)) ∧ W j (c (.inr j)) < 0 := by
    have he : τ (c (.inr j)) = .inr j := (Equiv.ofBijective τ hbij).apply_symm_apply _
    unfold τ at he
    split at he
    · cases he
    · rename_i hx
      have hj := Sum.inr.inj he
      rw [hj] at hx
      have ho := hf (c (.inr j))
      rw [hj] at ho
      exact ⟨ho,lt_of_not_ge hx⟩
  refine ⟨c,⟨fun j => (hleft j).1,fun j => (hright j).1⟩,?_⟩
  intro j
  obtain ⟨hl,hb⟩ := localize h hL (hleft j).1
  obtain ⟨hr,hc⟩ := localize h hL (hright j).1
  unfold pairAt
  exact ⟨by dsimp; nlinarith [(hleft j).2], by dsimp; nlinarith [(hright j).2], hb,hc⟩

variable {c : Layout m n}

theorem Grouped.mid_eq (h : Grouped W c) (j : Fin n) (x : Fin m → ℝ) :
    mid W x j = W j (c (.inl j))*x (c (.inl j)) + W j (c (.inr j))*x (c (.inr j)) := by
  rw [mid, ← c.sum_comp, Fintype.sum_sum_type]
  congr 1
  · rw [Finset.sum_eq_single j]
    · intro k _ hk
      rw [h.left k j (Ne.symm hk),zero_mul]
    · simp
  · rw [Finset.sum_eq_single j]
    · intro k _ hk
      rw [h.right k j (Ne.symm hk),zero_mul]
    · simp

theorem owns_out {i : Fin m} {j : Fin n} (h : Owns W j i)
    (x b : Fin m → ℝ) : output W b x i = relu (W j i * mid W x j + b i) := by
  rw [output, Finset.sum_eq_single j]
  · intro k _ hk
    rw [h k hk,zero_mul]
  · simp

theorem Grouped.price (h : Grouped W c) (hs : 0 < s) (hs' : s < 1)
    (j : Fin n) (b : Fin m → ℝ) :
    risk s W b (c (.inl j)) + risk s W b (c (.inr j)) = (pairAt W b c j).price s := by
  let p := pairAt W b c j
  have hf : Continuous (Function.uncurry (tiedLoss p.w (-p.r) p.b p.c)) := by
    unfold Function.uncurry tiedLoss relu
    fun_prop
  cases m with
  | zero => exact Fin.elim0 (c (.inl j))
  | succ l =>
    unfold risk Block.price
    rw [← integral_add (input_integrable hs.le hs'.le (err_cont _ _ _))
      (input_integrable hs.le hs'.le (err_cont _ _ _)),
      ← integral_pair_mixture hs.le hs'.le hf, ← integral_pair_eval hs.le hs'.le
        (c (.inl j)) (c (.inr j)) (by simp) hf]
    apply integral_congr_ae
    filter_upwards with x
    simp only [err, owns_out (h.left j),owns_out (h.right j),h.mid_eq,p,pairAt,neg_neg,tiedLoss]

theorem Grouped.decompose (h : Grouped W c) (hs : 0 < s) (hs' : s < 1)
    (b : Fin m → ℝ) :
    loss s W b = ∑ j, (pairAt W b c j).price s := by
  rw [loss_eq_sum hs.le hs'.le, ← c.sum_comp, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  simp_rw [h.price hs hs']

#print axioms packing
#print axioms Grouped.decompose

end
end MAIS.AlignmentFrontier.Tied.Pair
