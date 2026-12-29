import HalfProper
import LogRank.RealMenuFree

noncomputable section
open Finset StructureCompetition Module
namespace HalfTest

variable {ι X Y : Type} [Fintype ι] [DecidableEq ι] [Fintype Y]

def restriction (p : ι → Y) : (Y → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun z := fun i => z (p i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [DecidableEq ι] in
theorem projected (p : ι → Y) {q : ℕ} (hq : q < Fintype.card ι)
    (L : Submodule ℝ (Y → ℝ)) (hl : finrank ℝ L ≤ q) :
    ∃ x : ι → ℝ, totalAbs x univ = 6 ∧ ∀ z ∈ L, ∑ i, x i * z (p i) = 0 := by
  have ht : L.map (restriction p) < ⊤ := by
    apply Submodule.lt_top_of_finrank_lt_finrank
    rw [finrank_pi]
    exact ((Submodule.finrank_map_le _ L).trans hl).trans_lt hq
  obtain ⟨x,hx,hz⟩ := functional _ ht
  exact ⟨x,hx,fun z h => hz (restriction p z) ⟨z,h,rfl⟩⟩

theorem readBound (p : ι → Y) (s : Finset ι) (x : ι → ℝ)
    (hx : totalAbs x univ = 6) (hs : 1 ≤ |∑ i ∈ s, x i|)
    (y z : Y → ℝ) (hz : ∑ i, x i * z (p i) = 0)
    {δ : ℝ} (hd : ∀ i, |(bits s i).re - y (p i)| ≤ δ) :
    1/6 - δ ≤ dist y z := by
  have e : ∑ i, x i * ((bits s i).re - z (p i)) = ∑ i ∈ s, x i := by
    simp only [mul_sub,sum_sub_distrib,hz,sub_zero,dot]
  have h : 1 ≤ 6 * (δ + dist y z) := by
    rw [← hx,totalAbs,Finset.sum_mul]
    apply hs.trans
    rw [← e]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply sum_le_sum
    intro i _
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rw [← Real.dist_eq]
    exact (dist_triangle _ (y (p i)) _).trans
      (add_le_add (by rw [Real.dist_eq]; exact hd i) (dist_le_pi_dist _ _ _))
  linarith

open LogRank LogRank.RealMenu

theorem changed {K : Set (Y → ℝ)} (hK : IsCompact K) (p : ι → Y)
    {q : ℕ} (hq : q < Fintype.card ι) {δ : ℝ}
    (hc : ∀ s : Finset ι, ∃ y ∈ K, ∀ i, |(bits s i).re - y (p i)| ≤ δ) :
    1/6 - δ ≤ W (freeStrategy Y q) K 2 := by
  classical
  apply le_csInf (W_set_nonempty (freeStrategy Y q) K (by decide : 1 ≤ 2))
  rintro _ ⟨T,ht,hT,rfl⟩
  obtain ⟨b,c,hc'⟩ : ∃ b c, ∀ a ∈ T, a=b ∨ a=c := by
    rcases hT.eq_or_lt with eq | lt
    · obtain ⟨b,c,_,rfl⟩ := card_eq_two.mp eq
      exact ⟨b,c,by simp⟩
    obtain ⟨b,hb⟩ := ht
    exact ⟨b,b,fun a ha => Or.inl (card_le_one.mp (by omega : T.card ≤ 1) a ha b hb)⟩
  obtain ⟨u,hu,hb⟩ := projected p hq b.val b.property
  obtain ⟨v,hv,hd⟩ := projected p hq c.val c.property
  obtain ⟨s,us,vs⟩ := shared u v hu hv
  obtain ⟨x,xK,hx⟩ := hc s
  refine le_trans ?_ (menuPointErr_le_menuErr _ hK T ht xK)
  refine Finset.le_inf' ht _ ?_
  intro a ha
  rw [strategyErr_eq_infDist_S, Metric.le_infDist (freeStrategy_nonempty _ _ _)]
  intro z hz
  rcases hc' a ha with rfl|rfl
  · exact readBound p s u hu us _ z (hb z hz) hx
  · exact readBound p s v hv vs _ z (hd z hz) hx

theorem intact [Finite X] (g : X → Y → Bool) (p : ι → Y)
    {q : ℕ} (hq : q < Fintype.card ι)
    (hc : ∀ s : Finset ι, ∃ x, ∀ i, g x (p i) = true ↔ i ∈ s) :
    1/6 ≤ freeMenuError g q 2 := by
  rw [← sub_zero (1/6 : ℝ)]
  refine changed (targets_compact g) p hq ?_
  intro s
  obtain ⟨x,hx⟩ := hc s
  refine ⟨_,row_target g x,fun i => ?_⟩
  change |(bits s i).re - bitMatrix g x (p i)| ≤ 0
  by_cases h : i ∈ s <;> simp [bits,bitMatrix_apply,hx,h]

end HalfTest
