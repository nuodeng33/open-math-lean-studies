module

public import LogRank.GraftTail

/-! At least half the current labels pass every unit-direction test. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Graft

open Finset Matrix Moment Real PaneFlow
open scoped Classical

variable {X H Y : Type} [Fintype H] [Fintype Y]
  {K m n : ℕ} {x : X → H → ℝ} {U W : Finset X} {S : Y → Matrix H (Fin m) ℝ}

set_option exponentiation.threshold 70000

private theorem keep_all {A : Type} [Fintype A] (Bad : X → A → Prop) {B : ℝ}
    (hne : W.Nonempty)
    (hB : ∀ a, (∑ i ∈ W, if Bad i a then (1:ℝ) else 0) ≤ B)
    (hc : 2 * ((Fintype.card A : ℝ) * B) ≤ W.card) :
    ∃ V ⊆ W, V.Nonempty ∧ W.card ≤ 2 * V.card ∧ ∀ i ∈ V, ∀ a, ¬ Bad i a := by
  let P := fun i => ∃ a, Bad i a
  have ht (i : X) : (if P i then (1:ℝ) else 0) ≤ ∑ a, if Bad i a then (1:ℝ) else 0 := by
    split
    · rename_i h
      obtain ⟨a,ha⟩ := h
      have h₀ := single_le_sum (s := univ) (f := fun j => if Bad i j then (1:ℝ) else 0)
        (fun _ _ => by split <;> norm_num) (mem_univ a)
      rwa [ite_eq_left ha] at h₀
    · exact sum_nonneg fun _ _ => by split <;> norm_num
  have hh := sum_le_sum (s := W) fun i _ => ht i
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,sum_comm] at hh
  have hb := (mul_le_mul_of_nonneg_left (hh.trans (sum_le_sum (s := univ) fun a _ => hB a))
    (by norm_num : (0:ℝ) ≤ 2))
  rw [sum_const,card_univ,nsmul_eq_mul] at hb
  have hn : 2 * (W.filter P).card ≤ W.card := by exact_mod_cast hb.trans hc
  let V := W.filter (fun i => ¬ P i)
  have he : (W.filter P).card + V.card = W.card := card_filter_add_card_filter_not P
  have hw := hne.card_pos
  refine ⟨V,filter_subset _ _,card_pos.mp (by omega),by omega,?_⟩
  intro i hi a ha
  exact (mem_filter.mp hi).2 ⟨a,ha⟩

variable [Nonempty H] [Nonempty Y]

theorem arm_many (hx : Tail K U x) (hw : W ⊆ U) (hne : W.Nonempty)
    (hl : log ((U.card:ℝ) / W.card) ≤ (K:ℝ)^50000)
    (hu : ∀ i ∈ U, x i ⬝ᵥ x i ≤ 1) (hK : 10^10 ≤ K) (hm : 0 < m) (hmK : m ≤ K^3000)
    (hs : Flat (K:ℝ) S) (ho : Thin S) :
    ∃ V ⊆ W, V.Nonempty ∧ W.card ≤ 2 * V.card ∧
      ∀ i ∈ V, ∀ c, c ⬝ᵥ c = 1 → test (arm S c)ᵀ (x i) ≤ 100 / (m:ℝ)^2 := by
  have hk : 0 < K := by omega
  obtain ⟨f,hf,hc⟩ := grid_exists hm (pow_pos hk 8000)
  let Bad := fun i g => 17 / (m:ℝ)^2 < test (arm S (f g))ᵀ (x i)
  obtain ⟨V,hv,hn,hh,hg⟩ := keep_all Bad hne
    (fun g => arm_tail hx hw hK hm hmK hs ho (hf g)) (grid_charge hw hne hl hK hmK)
  refine ⟨V,hv,hn,hh,?_⟩
  intro i hi c hu'
  obtain ⟨g,hd⟩ := hc c hu'
  exact arm_near hK hm hmK hs (hu i (hw (hv hi))) hd (le_of_not_gt (hg i hi g))

end LogRank.Graft
