module

public import FixedXC.SpatialWeak
public import FixedXC.Power

/-! Endpoint support permits the rank-d power bound twice on lists in
ambient dimension d. At odd d weak ordering of maximal minors suffices. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace FixedXC.Spatial

open PolygonXC
variable {n d : ℕ} {l u : Fin n} {J : Type}

private theorem rank_power (hn : 2 ≤ n) (d : ℕ) :
    RankCost d (n-1) (2 * ((n-1 : ℕ) : ℝ) ^ (1 - gain d)) ∧
    RankCost d n (2 * (2 * ((n-1 : ℕ) : ℝ) ^ (1 - gain d))) := by
  have hn' : 0 < n-1 := by omega
  refine ⟨fun _ M h hM => Power.matrix (Power.geometric d) hn' M h hM,fun _ M h hM => ?_⟩
  obtain ⟨r,hr,hw⟩ := Power.matrix (Power.geometric d) (by omega) M h hM
  have hg : 0 ≤ 1 - gain d := by linarith only [gain_le_half d]
  have h₂ : (2:ℝ)^(1-gain d) ≤ 2 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (show 1 - gain d ≤ 1 by linarith only [gain_pos d])).trans_eq (Real.rpow_one 2)
  have ha : (n:ℝ) ≤ 2 * ((n-1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 2*(n-1))
  have hle := Real.rpow_le_rpow (Nat.cast_nonneg n) ha hg
  rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)] at hle
  refine ⟨r,hr.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num : (0:ℝ) ≤ 2)),hw⟩
  exact hle.trans (mul_le_mul_of_nonneg_right h₂ (Real.rpow_nonneg (Nat.cast_nonneg _) _))

theorem EndSigns.power_width {P : Fin n → Row (d+1)}
    (h : EndSigns P l u) (hn : 2 ≤ n) (hl : l.val = 0) (hu : u.val + 1 = n)
    (hlo : P l ≠ 0) (hup : P u ≠ 0)
    (F : J → TestForm (d+1)) (hp : ∀ i j, 0 ≤ F j (P i)) :
    ∃ r : ℕ, (r : ℝ) ≤ 4 * ((n-1 : ℕ) : ℝ) ^ (1 - gain d) ∧
      Width (fun i j => F j (P i)) r := by
  obtain ⟨hcost,hflat⟩ := rank_power hn d
  obtain ⟨r,hr,hw⟩ := h.width hl hu hlo hup hcost hflat F hp
  exact ⟨r,by linarith,hw⟩

/-- No parity restriction is needed when the supporting signs are supplied. -/
theorem endpoint_power_extension {p : Fin n → Point d}
    (h : EndSigns (homogenize p) l u) (hn : 2 ≤ n) (hl : l.val = 0) (hu : u.val + 1 = n) :
    ∃ r : ℕ, (r : ℝ) ≤ 4 * ((n-1 : ℕ) : ℝ) ^ (1 - gain d) ∧
      HasExtendedFormulation (convexHull ℝ (Set.range p)) r := by
  obtain ⟨hcost,hflat⟩ := rank_power hn d
  obtain ⟨r,hr,hw⟩ := h.extension hl hu hcost hflat
  exact ⟨r,by linarith,hw⟩

/-- Every weakly ordered list in odd dimension uses the exponent
corresponding to one less homogeneous coordinate. -/
theorem weak_odd_extension (odd : Odd d) (hn : 2 ≤ n)
    (p : Fin n → Point d) (h : WeakOrder (homogenize p)) :
    ∃ r : ℕ, (r : ℝ) ≤ 4 * ((n-1 : ℕ) : ℝ) ^ (1 - gain d) ∧
      HasExtendedFormulation (convexHull ℝ (Set.range p)) r :=
  endpoint_power_extension (h.endSigns odd ⟨0,by omega⟩ ⟨n-1,by omega⟩)
    hn rfl (by change n-1+1 = n; omega)

theorem weak_odd_bound (odd : Odd d) (hn : 2 ≤ n)
    (p : Fin n → Point d) (h : WeakOrder (homogenize p)) :
    (extensionComplexity (convexHull ℝ (Set.range p)) : ℝ) ≤
      4 * ((n-1 : ℕ) : ℝ) ^ (1 - gain d) := by
  obtain ⟨r,hr,hw⟩ := weak_odd_extension odd hn p h
  exact (Nat.cast_le.mpr (extensionComplexity_le hw)).trans hr

end FixedXC.Spatial
