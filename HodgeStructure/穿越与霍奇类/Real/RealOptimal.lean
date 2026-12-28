import RealTests
import RealScale
open Finset OrderWindow
open scoped Classical
noncomputable section
namespace BoundaryGram

variable {s n : ℕ} {R : ℝ} {T : Finset ℕ}

/-- Even if the row weights, dimension and a zero row are common,
the full score can differ at the prescribed R and horizon n. -/
theorem score_pair (hR : R ≠ 0) (hp : ∀ k ∈ T, 0 < k) (ht : T.card < 2*s)
    (hmiss : ¬ Icc 1 n ⊆ T) :
    ∃ z y : Fin (2*s+1) → Fin (2*s+1) → ℝ, ∃ c : Fin (2*s+1) → ℝ,
      (∃ a, z a = 0 ∧ y a = 0) ∧ (entries z).card ≤ s ∧ (entries y).card ≤ s ∧
      probes z c T = probes y c T ∧ score z c R n ≠ score y c R n := by
  obtain ⟨k,hk,hkt⟩ := not_subset.mp hmiss
  obtain ⟨hk,hle⟩ := mem_Icc.mp hk
  obtain ⟨U,hu,hu',hku⟩ := hide ht hkt
  obtain ⟨z,y,c,⟨a,ha,ha'⟩,hz,hy,he⟩ := prescribed_pair hu'
  have hd : ∃ j < n, moment z c 0 j ≠ moment y c 0 j := by
    refine ⟨k-1,by omega,fun h => hku ?_⟩
    simpa only [Nat.sub_add_cancel hk] using (he _).mp h
  obtain ⟨b,_,hb⟩ := scaled_score z y c hR hd
  refine ⟨_,_,c,⟨a,?_,?_⟩,(scale_card z b).trans hz.le,(scale_card y b).trans hy.le,?_,hb⟩
  · simp [ha]
  · simp [ha']
  funext i
  unfold probes
  have h : i.val-1+1 ∈ U := by
    rw [Nat.sub_add_cancel (hp _ i.property)]
    exact hu i.property
  rw [scale_moment,scale_moment,(he _).mpr h]

theorem decode_small_iff (hR : R ≠ 0) (hp : ∀ k ∈ T, 0 < k) (ht : T.card < 2*s) :
    Decodes s n R T ↔ Icc 1 n ⊆ T := by
  refine ⟨?_,decode_direct⟩
  rintro ⟨f,hf⟩
  by_contra hm
  obtain ⟨z,y,c,⟨a,ha,ha'⟩,hz,hy,he,hn⟩ := score_pair hR hp ht hm
  exact hn ((hf z c ⟨a,ha⟩ hz).symm.trans
    ((congrArg f he).trans (hf y c ⟨a,ha'⟩ hy)))

/-- On alternating sets this is a complete criterion, not just a bound. -/
theorem decode_iff (hR : R ≠ 0) (hp : ∀ k ∈ T, 0 < k) (ha : Alternates T) :
    Decodes s n R T ↔ Icc 1 n ⊆ T ∨ 2*s ≤ T.card := by
  rcases lt_or_ge T.card (2*s) with ht|ht
  · simp only [decode_small_iff hR hp ht,not_le.mpr ht,or_false]
  exact iff_of_true (decode_large hp ha ht) (Or.inr ht)

theorem decode_minimum (s n : ℕ) (hR : R ≠ 0) :
    IsLeast {k : ℕ | ∃ T : Finset ℕ, T.card = k ∧ (∀ i ∈ T, 0 < i) ∧ Decodes s n R T}
      (min n (2*s)) := by
  let q := min n (2*s)
  have hc : (Icc 1 q).card = q := by rw [Nat.card_Icc]; omega
  refine ⟨⟨Icc 1 q,hc,fun _ hi => (mem_Icc.mp hi).1,decode_initial hc.ge ?_⟩,?_⟩
  · rw [hc]
  rintro k ⟨T,rfl,hp,hd⟩
  rcases lt_or_ge T.card (2*s) with ht|ht
  · have h := card_le_card ((decode_small_iff hR hp ht).mp hd)
    rw [Nat.card_Icc] at h
    omega
  exact (min_le_right _ _).trans ht

end BoundaryGram
end
