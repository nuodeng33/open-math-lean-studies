module
public import RollingFourier.EmpiricalJoint
public import RollingFourier.EmpiricalDeterministic
public import RollingFourier.OccupancyToMass

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open Finset OriginalOuter
noncomputable section
variable {A : Type}

lemma occupancy_prefix_restrict (T N : ℕ) (hTN : T≤N) (Y : ℕ→ℤ) (b : ℕ)
    (hgood : ¬∃ J : Finset (Fin N), J.card=16*b ∧ (J.image (fun i=>Y i.val)).card≤b) :
    ¬∃ J : Finset (Fin T), J.card=16*b ∧ (J.image (fun i=>Y i.val)).card≤b := by
  classical
  intro H
  obtain ⟨J,hJ,hcard⟩ := H
  let e : Fin T↪Fin N := ⟨Fin.castLE hTN,Fin.castLE_injective hTN⟩
  apply hgood
  refine ⟨J.map e,by simpa using hJ,?_⟩
  have H : (J.map e).image (fun i=>Y i.val)=J.image (fun i=>Y i.val) := by
    ext a
    simp [e]
  rwa [H]

lemma multiplicity_good_count (x : A→ℤ) (ω : ℕ→A) (N b : ℕ)
    (hgood : (fun i : Fin N=>ω i.val)∉multiplicityBad x N b) :
    ∀ z : ℤ, (∑ i∈range N, if x (ω i)=z then (1:ℝ) else 0)≤b := by
  classical
  intro z
  let S := (univ : Finset (Fin N)).filter (fun i=>x (ω i.val)=z)
  have hc : S.card≤b := by
    by_contra! H
    obtain ⟨J,hJ,hcard⟩ := exists_subset_card_eq (show b+1≤S.card by omega)
    apply hgood
    exact ⟨J,hcard,z,fun i hi=>(mem_filter.1 (hJ hi)).2⟩
  rw [← Fin.sum_univ_eq_sum_range]
  rw [← sum_filter]
  simpa [S] using (show (S.card:ℝ)≤b by exact_mod_cast hc)

/-- Actual prefix pair atom from original stopped pairs, full supplied
list multiplicity, and exact diagonal count. -/
theorem empirical_prefix_pair_from_checks (x : A→ℤ) (ω : ℕ→A) (N T : ℕ) (hTN : T≤N) (hT : 0<T)
    (z : ℤ) (cap Δ B : ℝ) (hcap : 0≤cap) (hB : 0≤B)
    (hmult : ∀ a : ℤ, (∑ i∈range N, if x (ω i)=a then (1:ℝ) else 0)≤B)
    (hpair : (∑ i∈range T, (noExcess (fun i ω=>ω i) x i B).indicator
      (fun ω=>∑ j∈range i, if x (ω j)+x (ω i)=z then (1:ℝ) else 0) ω)≤
      (∑ i∈range T,(i:ℝ)*cap)+Δ) :
    OriginalOuter.atom (prodWeight (prefixWeight : Fin T→ℝ) prefixWeight)
      (fun p : Fin T × Fin T => x (ω p.1.val)+x (ω p.2.val)) z≤cap+(2*Δ+B)/(T:ℝ)^2 := by
  rw [stopped_equals_ordinary x ω N T hTN B z hmult] at hpair
  have hm (a : ℤ) : (∑ i∈range T, if x (ω i)=a then (1:ℝ) else 0)≤B :=
    (sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hTN) (fun _ _ _=>by split <;> norm_num)).trans (hmult a)
  have hd := diagonal_count_bound (fun i=>x (ω i)) z T B hB hm
  rw [empirical_pair_atom T (fun i=>x (ω i.val)) hT z]
  have hsum : (∑ i : Fin T, ∑ j : Fin T, if x (ω i.val) + x (ω j.val) = z then (1:ℝ) else 0) =
      ∑ i ∈ range T, ∑ j ∈ range T, if x (ω i) + x (ω j) = z then (1:ℝ) else 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => ∑ j : Fin T, if x (ω i) + x (ω j.val) = z then (1:ℝ) else 0)]
    apply sum_congr rfl
    intro i _
    exact Fin.sum_univ_eq_sum_range (fun j => if x (ω i) + x (ω j) = z then (1:ℝ) else 0) T
  rw [hsum]
  exact normalized_pair_count_bound (fun i=>x (ω i)) z T hT cap Δ B hcap hpair hd
end
end MultiplicationBudget.RollingFourier
