module

public import LogRank.SlopeParams

/-! The threshold in the protocol may depend on the constant in the inversion theorem. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BrookRun

open Real Refine Rounds Slope

structure Room (C : ℝ) (B k : ℕ) (c : ℝ) : Prop where
  lower : 2 ≤ C
  upper : C ≤ c
  price : C^(2*k) ≤ B

theorem room_feasible {C : ℝ} (hc : 2 ≤ C) :
    ∃ n, ∀ p s B : ℕ, n ≤ p → Parameters p s B →
      ∃ k c, Settings p s B k c ∧ Room C B k c := by
  obtain ⟨n,hn⟩ := Slope.feasible
  obtain ⟨m,hm⟩ := exists_nat_ge (C^(2*8000000:ℕ))
  refine ⟨max m n,?_⟩
  intro p s B hp h
  have hs : p ≤ s := le_trans (Nat.le_mul_of_pos_left _ (by decide)) h.scale
  have hc₁ : 1 ≤ C := by linarith
  have hc' := hm.trans (Nat.cast_le.mpr ((max_le_iff.mp hp).1.trans hs))
  obtain ⟨k,c,g⟩ := hn p s B (max_le_iff.mp hp).2 h
  have hb := g.budget
  have he : lastLength (8001*p) (8000000*p) ≤ lastLength (8001*p) k := by
    rw [length_eq,length_eq]
    exact Nat.mul_le_mul_left _ hb
  have hg : Settings p s B (8000000*p) c :=
    ⟨h,g.many,le_rfl,g.floor,g.root,(mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hb)
      (by norm_num : (0:ℝ) ≤ 8)).trans g.room,
      (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left 256 hb)).trans g.price,
      g.reserve,g.cap,(Nat.add_le_add_right (Nat.add_le_add he he) 1).trans g.length,
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hb)).trans g.count⟩
  refine ⟨_,_,hg,hc,?_,?_⟩
  · apply le_of_pow_le_pow_left₀ (by decide : 1000 ≠ 0) (zero_le_one.trans g.one)
    rw [g.root]
    exact (pow_le_pow_right₀ hc₁ (by decide : 1000 ≤ 2*8000000)).trans hc'
  rw [← Nat.mul_assoc,pow_mul,h.power,Nat.cast_pow]
  exact pow_le_pow_left₀ (by positivity) hc' _

end LogRank.BrookRun
