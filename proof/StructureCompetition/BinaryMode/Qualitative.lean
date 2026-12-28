module

public import StructureCompetition.BinaryMode.Parity
public import StructureCompetition.BinaryMode.Nearest

/-! The local-to-global theorem for every full real tensor with one binary mode. -/

@[expose] public section

namespace StructureCompetition.BinaryMode
open TensorProduct Filter Topology Set Module
open scoped RealInnerProductSpace TensorProduct
noncomputable section

variable {m n : ℕ} {T : Tensor m n}

theorem third_energy (hn : 0<n) (hm : n≤m)
    (hs : spectral T=1) (h : ThirdOrder T) :
    energy T=capacity m n := by
  obtain ⟨k,D,hd⟩ := (feasible_iff_completion hn).mp hs.le
  have hw : Whole T D := by
    intro x y
    rw [hd,one_mul]
  have ht := whole_energy hw
  by_cases hz : D=0
  · rw [(energy_zero_iff D).mpr hz,add_zero] at ht
    have le := energy_capacity T
    rw [hs,one_pow,mul_one] at le
    apply le_antisymm le
    rw [capacity]
    split <;> linarith
  have he := one_hidden hn hm hw h hz
  obtain ⟨v,b,hv,zero,cover⟩ := missing_pair hn hm hw h hz
  obtain ⟨eq,_⟩ := other_column hn hm hw h hz b zero cover
  subst m
  have loss : energy T=2*(n:ℝ)-1 := by linarith only [he,ht]
  obtain ⟨A,J,hJ,_⟩ := exceptional_slices hn hs loss hv zero
  have ho := partial_odd hn hv hJ
  rwa [capacity,ite_eq_left (And.intro rfl ho)]

theorem maximum_energy (hn : 0<n) (hm : n≤m)
    (hs : spectral T=1) (h : EnergyMaximum T) :
    energy T=capacity m n :=
  third_energy hn hm hs (maximum_third h)

theorem local_iff_global (hn : 0<n) (hm : n≤m) :
    LocalMinimum T ↔ GlobalMinimum T := by
  refine ⟨fun h => ?_,global_is_local⟩
  exact global_of_normalized hn hm h.1 (maximum_energy hn hm
    (spectral_normalized hn h.1) (normalized_maximum hn h))

theorem local_iff_value (hn : 0<n) (hm : n≤m) (ht : T≠0) :
    LocalMinimum T ↔ (ratio T)^2 = 1/capacity m n :=
  (local_iff_global hn hm).trans (global_iff_ratio hn hm ht)

theorem local_ordinary (hn : 0<n) (hm : n≤m) (he : ¬(m=n ∧ Odd n))
    (hs : spectral T=1) : LocalMinimum T ↔ OrthogonalMultiplication T :=
  (local_iff_global hn hm).trans (ordinary_classification hn hm he hs)

theorem local_exceptional (ho : Odd n) {S : Tensor n n} (hs : spectral S=1)
    (h : LocalMinimum S) :
    ∃ (b : BinaryFrame) (v : Vec n) (A : Vec n ≃ₗᵢ[ℝ] Vec n)
      (J : Vec n →ₗ[ℝ] Vec n), ‖v‖=1 ∧ PartialComplex J v ∧
      (∀ x y, S (x ⊗ₜ[ℝ] y) = A (⟪b 1,x⟫ • y + ⟪b 0,x⟫ • J y)) ∧
      ∀ x y, ‖x‖=1 → ‖y‖=1 → (Contact S x y ↔ ⟪b 0,x⟫=0 ∨ ⟪v,y⟫=0) := by
  have g := (local_iff_global ho.pos le_rfl).mp h
  obtain ⟨u,v,hu,hv,hz,hc⟩ := odd_contacts ho g
  obtain ⟨b,hb⟩ := basis_at (finrank_vec 2) 0 hu
  rw [←hb] at hz hc
  have he := (odd_classification ho h.1).mp g
  rw [OneLoss,hs,one_pow,mul_one] at he
  obtain ⟨A,J,hJ,eq⟩ := exceptional_slices ho.pos hs he hv hz
  exact ⟨b,v,A,J,hv,hJ,eq,hc⟩

theorem binary_mode (hn : 2≤n) (hm : n≤m) (h : LocalMinimum T) :
    GlobalMinimum T ∧ (ratio T)^2 = 1/(if m=n ∧ Odd n then 2*(n:ℝ)-1 else 2*(n:ℝ)) ∧
      (∃ v, ‖v‖=1 ∧ ∀ x, ‖x‖=1 → Contact T x v) ∧
      ∃ P : ℝ → Tensor m n, Function.Injective P ∧ ∀ t, Nearest T (P t) := by
  have hp : 0<n := by omega
  have hg := (local_iff_global hp hm).mp h
  exact ⟨hg,(local_iff_value hp hm h.1).mp h,common_contact_factor hn hm hg,
    nearest_family hn hm hg⟩

end
end StructureCompetition.BinaryMode
