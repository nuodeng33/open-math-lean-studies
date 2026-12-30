module

public import LogRank.HaloFusion
public import Mathlib.Analysis.LocallyConvex.Separation

/-! An exact finite-dimensional alternative. The tests need only strictly positive weights. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Layers

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture
open LogRank.Halo
variable {X Y I J : Type} {n d r k : ℕ} {f : X → Y → Bool}
variable {U V : Submodule ℝ (X → ℝ)}
variable {E O G H : Matrix X X ℝ}
variable {a b s t : ℝ}

theorem minimax [Fintype X] {S : Set (X → ℝ)} (hc : Convex ℝ S)
    (hk : IsCompact S)
    (h : ∀ p : X → ℝ, (∀ i, 0 < p i) → ∃ z ∈ S, ∑ i, p i * z i ≤ 0) :
    ∃ z ∈ S, ∀ i, z i ≤ 0 := by
  by_contra hn
  have hdis : Disjoint (Set.Iic (0 : X → ℝ)) S := by
    exact Set.disjoint_left.mpr fun z hz hS => hn ⟨z,hS,hz⟩
  obtain ⟨L,u,v,hu,hlt,hv⟩ := geometric_hahn_banach_closed_compact
    (convex_Iic _) isClosed_Iic hc hk hdis
  have h0 : 0 < u := by simpa using hu 0 Set.self_mem_Iic
  let w : X → ℝ := fun i => L (Pi.single i 1)
  have hw (i : X) : 0 ≤ w i := by
    by_contra! hi
    let t := u / w i
    have hneg : t < 0 := div_neg_of_pos_of_neg h0 hi
    have hvec : t • Pi.single i (1 : ℝ) ≤ (0 : X → ℝ) := by
      intro j
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Pi.single_apply]
      split <;> simp [hneg.le]
    have he := hu _ hvec
    rw [map_smul,smul_eq_mul] at he
    exact (ne_of_lt he) (div_mul_cancel₀ _ hi.ne)
  have hd (z : X → ℝ) : ∑ i, w i * z i = L z := by
    calc
      _ = ∑ i, L (Pi.single i (z i)) := by
        apply sum_congr rfl
        intro i _
        have he : Pi.single i (z i) = z i • (Pi.single i 1 : X → ℝ) := by
          ext j
          simp only [Pi.single_apply,Pi.smul_apply,smul_eq_mul]
          split <;> simp
        rw [he,map_smul,smul_eq_mul,mul_comm]
      _ = _ := by rw [← map_sum, Finset.univ_sum_single]
  obtain ⟨z,hz,_⟩ := h (fun _ => 1) (fun _ => one_pos)
  obtain ⟨b,hb,hmin⟩ := hk.exists_isMinOn ⟨z,hz⟩
    (continuous_finsetSum univ (fun i _ => continuous_apply i)).continuousOn
  let m := ∑ i, b i
  let ε := u/(1+|m|)
  have hε : 0 < ε := by unfold ε; positivity
  have he : ε * |m| < u := by
    have e : ε * (1 + |m|) = u := div_mul_cancel₀ _ (by positivity)
    linarith
  obtain ⟨x,hx,hbnd⟩ := h (fun i => w i + ε) (fun i => add_pos_of_nonneg_of_pos (hw i) hε)
  have hm : -|m| ≤ ∑ i, x i := le_trans (neg_abs_le m) (hmin hx)
  simp_rw [add_mul, sum_add_distrib, hd, ← Finset.mul_sum] at hbnd
  linarith [mul_le_mul_of_nonneg_left hm hε.le,hv x hx]

end LogRank.Layers
