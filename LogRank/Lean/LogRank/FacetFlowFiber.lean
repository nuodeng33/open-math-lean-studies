module

public import LogRank.FacetFlowBegin
public import LogRank.TaperFlowFiber

/-! Common dyadic parameters for the two frames. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.FacetFlow

open Finset Real
open scoped Classical
open Matrix Moment Compression
variable {I J H L Z Y : Type} [Fintype I] [Fintype J] [Fintype H] [Fintype L] [Fintype Z]
    {U V T : Finset Y} {k s a m : ℝ}


variable {K e : ℕ} {x : Y → H → ℝ} {y : Y → L → ℝ}
    {z : Y → Z → ℝ} {Q F : Matrix Z (H × L) ℝ}

open HalveFlow PaneFlow

variable {p q : Pair H L} {i : Y}

theorem Job.fiber (h : Job K s x y z T F) (ht : U ⊆ T) (hu : U.Nonempty)
    (hl : Pair.live K F x y z U p) :
    ∃ V ⊆ U, V.Nonempty ∧ log ((U.card:ℝ) / V.card) ≤ (K:ℝ)^3 ∧
    ∃ (n : ℕ) (a : ℝ) (M : Y → Matrix H (Fin n) ℝ) (N : Y → Matrix L (Fin n) ℝ)
      (r : Y → ℝ), 0 < n ∧ ∀ i ∈ V, Good K (p.act F (z i)) n a (M i) (N i) (r i) := by
  have hk := h.hk
  let : NeZero K := ⟨by omega⟩
  have h0 (j : Y) (hj : j ∈ U) : ∃ c : Fin K × Fin K, ∃ M N r,
      Good K (p.act F (z j)) (2^c.1.val) (((2:ℝ)^c.2.val)⁻¹) M N r := by
    have ht' := hl.bound hj
    obtain ⟨l,b,M,N,r,hh⟩ := h.good (ht hj) (p := p)
      (ht'.1.trans (by norm_num)) (ht'.2.trans (by norm_num))
    exact ⟨(l,b),M,N,r,hh⟩
  choose! c hc using h0
  obtain ⟨V,hv,hn,hfee,d,hd⟩ := TaperFlow.fiber hu c
  have h1 (j : Y) (hj : j ∈ V) : ∃ M N r,
      Good K (p.act F (z j)) (2^d.1.val) (((2:ℝ)^d.2.val)⁻¹) M N r := by
    rw [← hd j hj]
    exact hc j (hv hj)
  choose! M N r hr using h1
  exact ⟨V,hv,hn,hfee,2^d.1.val,_,M,N,r,by positivity,hr⟩

end LogRank.FacetFlow
