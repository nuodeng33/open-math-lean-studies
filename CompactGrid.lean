module

public import Coding

@[expose] public section

noncomputable section
open Set Filter Topology
namespace Dictionary

def tau (l : ℕ) := ((1 : ℝ)/((2 : ℕ) : ℝ))^l

lemma tau_pos (l : ℕ) : 0 < tau l := by unfold tau; positivity

lemma small_tau {t : ℝ} (ht : 0 < t) : ∃ l ≥ 1, tau l < t := by
  have h : Tendsto tau atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  exact ((eventually_ge_atTop 1).and (h.eventually (gt_mem_nhds ht))).exists

variable {X : Type*} [MetricSpace X]

structure Grid (F : X → ℝ) where
  D : ℕ → Finset X
  F' : ℕ → X → ℝ
  ρ : ℕ → ℝ
  small : ∀ l, ρ l ≤ tau l
  net : ∀ l x, ∃ y ∈ D l, dist x y ≤ ρ l
  uniform : ∀ l x, |F' l x - F x| ≤ tau l
  nearby : ∀ l x y, dist x y ≤ ρ l → F' l y ≤ F' l x + tau l

namespace Grid
variable {F : X → ℝ} (G : Grid F)

theorem exists_nearby (l : ℕ) (x : X) :
    ∃ y ∈ G.D l, dist x y ≤ G.ρ l ∧ G.F' l y ≤ F x + 2 * tau l := by
  obtain ⟨y,hy,hxy⟩ := G.net l x
  exact ⟨y,hy,hxy,by linarith [G.nearby l x y hxy,(abs_le.mp (G.uniform l x)).2]⟩

variable [Nonempty X]

theorem net_nonempty (l : ℕ) : (G.D l).Nonempty := by
  obtain ⟨x,hx,_⟩ := G.net l (Classical.arbitrary X)
  exact ⟨x,hx⟩

def L (l : ℕ) := (G.D l).inf' (G.net_nonempty l) (G.F' l)

theorem min_upper (l : ℕ) (x : X) : G.L l ≤ F x + 2 * tau l := by
  obtain ⟨y,hy,_,h⟩ := G.exists_nearby l x
  exact (Finset.inf'_le _ hy).trans h

theorem bracket (l : ℕ) {x : X} (hx : ∀ y, F x ≤ F y) :
    G.L l - 2 * tau l ≤ F x ∧ F x ≤ G.L l + tau l := by
  refine ⟨by linarith [G.min_upper l x],?_⟩
  apply sub_le_iff_le_add.mp
  exact Finset.le_inf' _ _ fun y _ => by linarith [hx y,(abs_le.mp (G.uniform l y)).1]

/-- The empty minimum convention is expressed by universal quantification
    over qualifying elements of the finite grid. -/
def Test (s : X → ℝ) :=
  ∀ j : ℕ, 1 ≤ j → ∃ l : ℕ, 1 ≤ l ∧ ∀ y ∈ G.D l,
    1 / (j:ℝ) - G.ρ l ≤ s y → G.L l + tau l < G.F' l y - 2 * tau l

theorem sufficient {s : X → ℝ} (hs : LipschitzWith 1 s) (ht : G.Test s)
    {x : X} (hx : ∀ y, F x ≤ F y) : s x ≤ 0 := by
  by_contra! hp
  obtain ⟨j,hj⟩ := exists_nat_gt (1 / s x)
  have hj' : 0 < (j:ℝ) := lt_trans (by positivity) hj
  have hs' : 1 / (j:ℝ) < s x := (div_lt_iff₀ hj').mpr (by rw [mul_comm]; exact (div_lt_iff₀ hp).mp hj)
  obtain ⟨l,_,h⟩ := ht j (Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast hj'.ne'))
  obtain ⟨y,hy,hd,ha⟩ := G.exists_nearby l x
  have hb := hs.dist_le_mul x y
  rw [Real.dist_eq, NNReal.coe_one, one_mul] at hb
  have he := h y hy (by linarith [(abs_le.mp hb).2])
  linarith [(G.bracket l hx).2]

variable [CompactSpace X]

theorem strict_gap {s : X → ℝ} (hF : Continuous F) (hs : Continuous s)
    (hall : ∀ x, (∀ y, F x ≤ F y) → s x ≤ 0)
    {x : X} (hx : ∀ y, F x ≤ F y) {c : ℝ} (hc : 0 < c) :
    ∃ d : ℝ, 0 < d ∧ ∀ y, c ≤ s y → F x + d ≤ F y := by
  by_cases h : {y | c ≤ s y}.Nonempty
  · obtain ⟨z,hz,hm⟩ := (isClosed_le continuous_const hs).isCompact.exists_isMinOn h hF.continuousOn
    have hgt : F x < F z := lt_of_le_of_ne (hx z) fun he =>
      hc.not_ge (le_trans hz (hall z (fun y => he.symm.trans_le (hx y))))
    exact ⟨F z - F x,sub_pos.mpr hgt,fun y hy => by linarith [isMinOn_iff.mp hm y hy]⟩
  exact ⟨1,one_pos,fun y hy => (h ⟨y,hy⟩).elim⟩

theorem full_test (hF : Continuous F) {s : X → ℝ} (hs : LipschitzWith 1 s) :
    (∀ x, (∀ y, F x ≤ F y) → s x ≤ 0) ↔ G.Test s := by
  refine ⟨fun hall j hj => ?_,fun ht _ => G.sufficient hs ht⟩
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMinOn univ_nonempty hF.continuousOn
  have h : ∀ y, F x ≤ F y := fun y => isMinOn_iff.mp hx _ (mem_univ y)
  have hj' : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j by omega)
  obtain ⟨d,hd,hgap⟩ := strict_gap hF hs.continuous hall h
    (show 0 < 1 / (j:ℝ) / 2 by positivity)
  obtain ⟨l,hl,ht⟩ := small_tau (show 0 < min (1 / (j:ℝ) / 2) (d / 6) by positivity)
  obtain ⟨ht₁,ht₂⟩ := lt_min_iff.mp ht
  refine ⟨l,hl,fun y _ hy => ?_⟩
  have hsep := hgap y (by linarith [G.small l])
  linarith [(abs_le.mp (G.uniform l y)).1,G.min_upper l x]

#print axioms full_test
end Grid
end Dictionary
