import O4V2Ordered

/-! Both ordered-root rules on the physical frontier. No genericity
    hypothesis on q,h or y. In particular the first accepted squared cap
    may coincide with 1. -/
open scoped BigOperators Classical Topology
open MAIS.PolynomialBranches MAIS.RealQuantifierElimination
namespace MAIS.O4.V2
noncomputable section
open O4FirstCap Rank Set Select

variable {n m : ℕ} {t : Table} {q c : ℝ}

theorem variance_eq (q : ℝ) : variance (1-q) = q/3 - q^2/4 := by
  unfold variance; ring

theorem losses_least (ht : Correct n m t) (hm : n ≤ m) (hq : 0 < q) (hq' : q < 1)
    (hc : c ∈ Icc (0:ℝ) 1) :
    IsLeast (↑(losses t n m q c) : Set ℝ) (frontier m n (1-q) c) := by
  have hs := sub_nonneg.mpr hq'.le
  have hu : 1-q < 1 := sub_lt_self _ hq
  have hh : c^2 ∈ Icc (0:ℝ) 1 :=
    ⟨sq_nonneg _,by nlinarith [hc.1,hc.2]⟩
  have hr (y : ℝ) : t.run (input q (c^2) y) = true ↔ frontier m n (1-q) c ≤ y := by
    rw [ht hq hq' hh,Real.sqrt_sq hc.1]
  apply least_grid
  constructor
  · refine ⟨⟨?_,?_⟩,(hr _).mpr le_rfl⟩
    · obtain ⟨W,b,_,he⟩ := attainment n m hs hu hc.1 hc.2
      rw [← he]
      exact Finset.sum_nonneg fun i _ => row_nonneg W b i
    · obtain ⟨W,b,hg,hb⟩ := exists_orthogonal_baseline hm hs hu.le hc.1
      exact (cap_lower hg b).trans_eq hb
  · intro y hy
    exact (hr _).mp hy.2

theorem squares_least (ht : Correct n m t) (hm : n ≤ m) (hq : 0 < q) (hq' : q < 1)
    (hc : IsLeast (meeting m n (1-q)) c) :
    IsLeast (↑(squares t q (frontier m n (1-q) 1)) : Set ℝ) (c^2) := by
  have hs := sub_nonneg.mpr hq'.le
  have hu : 1-q < 1 := sub_lt_self _ hq
  let y := frontier m n (1-q) 1
  have hiff (h : ℝ) (hh : h ∈ Icc (0:ℝ) 1) :
      (other t).run (input q y h) = true ↔ Real.sqrt h ∈ meeting m n (1-q) := by
    rw [other_run,ht hq hq' hh]
    have hr : Real.sqrt h ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one,by simpa using hh.2⟩
    exact ⟨fun hp => ⟨⟨Real.sqrt_nonneg _,hr⟩,le_antisymm hp
      (frontier_antitone hm hs hu.le (Real.sqrt_nonneg _) hr)⟩,fun hp => hp.2.le⟩
  have h0 := hc.1.1.1
  have h1 := hc.1.1.2
  have hc2 : c^2 ∈ Icc (0:ℝ) 1 := ⟨sq_nonneg _,by nlinarith⟩
  apply least_grid
  constructor
  · exact ⟨hc2,(hiff _ hc2).mpr (by rw [Real.sqrt_sq h0]; exact hc.1)⟩
  · intro h hh
    have ht' := hc.2 ((hiff _ hh.1).mp hh.2)
    exact (pow_le_pow_left₀ h0 ht' 2).trans_eq (Real.sq_sqrt hh.1.1)

theorem ordered_rules (ht : Correct n m t) (hm : n ≤ m) (hq : 0 < q) (hq' : q < 1) :
    (∀ c ∈ Icc (0:ℝ) 1, IsLeast (↑(losses t n m q c) : Set ℝ) (frontier m n (1-q) c)) ∧
    ∃ L h, IsLeast (↑(losses t n m q 1) : Set ℝ) L ∧ L = frontier m n (1-q) 1 ∧
      IsLeast (↑(squares t q L) : Set ℝ) h ∧ IsLeast (meeting m n (1-q)) (Real.sqrt h) := by
  obtain ⟨c,hc⟩ := critical_exists hm (sub_nonneg.mpr hq'.le) (sub_lt_self _ hq)
  refine ⟨fun _ hd => losses_least ht hm hq hq' hd,_,c^2,
    losses_least ht hm hq hq' ⟨zero_le_one,le_rfl⟩,rfl,squares_least ht hm hq hq' hc,?_⟩
  rw [Real.sqrt_sq hc.1.1.1]
  exact hc

theorem reference_rules (hm : n ≤ m) (hq : 0 < q) (hq' : q < 1) :
    (∀ c ∈ Icc (0:ℝ) 1, IsLeast (↑(losses (reference n m) n m q c) : Set ℝ) (frontier m n (1-q) c)) ∧
    ∃ L h, IsLeast (↑(losses (reference n m) n m q 1) : Set ℝ) L ∧ L = frontier m n (1-q) 1 ∧
      IsLeast (↑(squares (reference n m) q L) : Set ℝ) h ∧ IsLeast (meeting m n (1-q)) (Real.sqrt h) :=
  ordered_rules (reference_correct n m) hm hq hq'

#print axioms losses_least
#print axioms squares_least
#print axioms ordered_rules
#print axioms reference_rules
end
end MAIS.O4.V2
