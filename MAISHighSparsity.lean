module

public import MAISTiedPacking

@[expose] public section

/-! Theorem 8. The sparse tied network has an attained global optimum,
and only the balanced optimal pairs attain it, for all sufficiently large S. -/
open Set Filter
open scoped BigOperators Topology
namespace MAIS.AlignmentFrontier.Tied.Pair
noncomputable section
variable {s : ℝ} {m n : ℕ}

def best (s : ℝ) := B₂ s (optRoot s)
def α (s : ℝ) := scale s (optRoot s)

def IsStack (s : ℝ) (W : Mat m n) (b : Fin m → ℝ) : Prop :=
  ∃ c : Layout m n, Grouped W c ∧ ∀ j,
    W j (c (.inl j)) = Real.sqrt (α s) ∧ W j (c (.inr j)) = -Real.sqrt (α s) ∧
    b (c (.inl j)) = α s * optRoot s ∧ b (c (.inr j)) = α s * optRoot s

theorem stack_attains (n : ℕ) (hs : 0 < s) (hs' : s < 1) :
    ∃ (W : Mat (2*n) n) (b : Fin (2*n) → ℝ), Sparse W ∧ loss s W b = n * best s := by
  obtain ⟨ha,hk⟩ := optRoot_spec hs hs'
  have ht : 0 < α s := ((lemma7 hs hs').2 _ ha hk).1
  have hmin : balanced s (α s) (α s * optRoot s) (α s * optRoot s) = best s :=
    (balanced_opt hs hs' ha hk ht.le _ _).2.mpr ⟨rfl,rfl,rfl⟩
  obtain ⟨c⟩ := Fintype.card_eq.mp
    (show Fintype.card (Slot n 0) = Fintype.card (Fin (2*n)) by simp [Slot,Fintype.card_sum,two_mul])
  refine ⟨stack c (Real.sqrt (α s)), offsets c s (α s*optRoot s),
    stack_sparse c _,?_⟩
  rw [stack_loss c hs.le hs'.le, Nat.cast_zero, zero_mul,zero_add]
  exact congrArg (fun a => (n:ℝ)*a) hmin

theorem global_lower (hn : 0 < n) (h : High (2*n) n s) {W : Mat (2*n) n}
    (hW : Sparse W) (b : Fin (2*n) → ℝ) :
    n * best s ≤ loss s W b ∧ (loss s W b = n * best s → IsStack s W b) := by
  have hs : 0 < s := by linarith [h.lo]
  obtain ⟨ha,hk⟩ := optRoot_spec hs h.hi
  have hu : n * best s ≤ n*(1-s)^2/3 := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (value_upper hs h.hi ha hk) (Nat.cast_nonneg _)
  by_cases hl : loss s W b ≤ n*(1-s)^2/3
  · obtain ⟨c,hc,hp⟩ := packing hn rfl h hW hl
    have hj (j : Fin n) := (hp j).optimum h.lo h.hi h.tight
    have hj' : ∀ j ∈ (Finset.univ : Finset (Fin n)),
        best s ≤ (pairAt W b c j).price s := fun j _ => (hj j).1
    have hsum : (∑ _j : Fin n, best s) = n * best s := by simp
    rw [hc.decompose hs h.hi,← hsum]
    refine ⟨Finset.sum_le_sum hj',?_⟩
    intro he
    refine ⟨c,hc,?_⟩
    intro j
    obtain ⟨hw,ht,hb,hc'⟩ := (hj j).2
      (((Finset.sum_eq_sum_iff_of_le hj').mp he.symm j (Finset.mem_univ _)).symm)
    have hw₀ : 0 ≤ (pairAt W b c j).w := by linarith [(hp j).w]
    have heq : Real.sqrt (α s) = (pairAt W b c j).w := by
      unfold α
      rw [← ht, Real.sqrt_sq hw₀]
    have heq' : -(pairAt W b c j).r = -Real.sqrt (α s) := by rw [heq,hw]
    rw [ht] at hb hc'
    refine ⟨heq.symm,?_,hb,hc'⟩
    simpa [pairAt] using heq'
  · exact ⟨hu.trans (not_le.mp hl).le,fun he => (hl (he.le.trans hu)).elim⟩

theorem Q_exact (hn : 0 < n) (h : High (2*n) n s) : Q (2*n) n s = n * best s := by
  obtain ⟨W,b,hW,hb⟩ := stack_attains n (by linarith [h.lo] : 0 < s) h.hi
  apply le_antisymm ((Q_le hW b s).trans hb.le)
  unfold Q
  refine le_csInf ⟨_,W,b,hW,rfl⟩ ?_
  rintro _ ⟨W',b',hW',rfl⟩
  exact (global_lower hn h hW' b').1

theorem full_limit (hn : 0 < n) :
    Tendsto (fun s => Q (2*n) n s/(1-s)^2) (𝓝[<] (1:ℝ)) (𝓝 ((n:ℝ)/3)) := by
  have h := opt_scaled_limit.const_mul (n:ℝ)
  rw [← mul_div_assoc,mul_one] at h
  apply h.congr'
  filter_upwards [eventual_high (2*n) n] with s hs
  simp only [Q_exact hn hs,best,mul_div_assoc]

/-- The entire high-sparsity statement, including existence and all minimizers. -/
theorem theorem8 (hn : 0 < n) :
    (∃ Sₙ : ℝ, Sₙ < 1 ∧ ∀ s ∈ Ioo Sₙ 1,
      Q (2*n) n s = n * F 2 s ∧ F 2 s = best s ∧ Q (2*n) n s = n * best s ∧
      (∃ (W : Mat (2*n) n) (b : Fin (2*n) → ℝ), Sparse W ∧ loss s W b = Q (2*n) n s) ∧
      ∀ (W : Mat (2*n) n) (b : Fin (2*n) → ℝ),
        Sparse W → loss s W b = Q (2*n) n s → IsStack s W b) ∧
    Tendsto (fun s => Q (2*n) n s/(1-s)^2) (𝓝[<] (1:ℝ)) (𝓝 ((n:ℝ)/3)) := by
  refine ⟨?_,full_limit hn⟩
  have h : ∀ᶠ s in 𝓝[<] (1:ℝ), High (2*n) n s ∧ High (2*1) 1 s :=
    (eventual_high (2*n) n).and (eventual_high (2*1) 1)
  obtain ⟨S,hS,h₁⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp h
  refine ⟨S,hS,?_⟩
  intro s hs
  obtain ⟨hm,h₂⟩ := h₁ hs
  have he : F 2 s = best s := by simpa [F] using Q_exact zero_lt_one h₂
  rw [Q_exact hn hm,he]
  exact ⟨rfl,rfl,rfl,stack_attains n (by linarith [hm.lo]) hm.hi,
    fun _ b hW => (global_lower hn hm hW b).2⟩

#print axioms theorem8

end
end MAIS.AlignmentFrontier.Tied.Pair
