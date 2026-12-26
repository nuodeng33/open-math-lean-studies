module

public import RankCompetition.NR01.ShadowAvailable

/-!
# A sparse signed mass functional at a clean perimeter edge
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Cubic

open Gon

variable {n : ℕ}

open Slice

namespace Restricted

variable {r d : ℕ} [NeZero n] (F : Restricted n r d) {i j a b x y : Fin n} {s t : Fin r}

open Real
open scoped Matrix
variable {U : Finset (Fin r)} {e : Fin n}

def massRow (e : Fin n) (s : Fin r) :=
  F.U (e-1) s + F.U (e+1) s - 2*cos (2*theta n)*F.U e s

def Wide : Prop :=
  ∀ e, 4 ≤ (univ.filter fun s => 0 < F.massRow e s).card

theorem trace (e i : Fin n) :
    F.massRow e ⬝ᵥ F.H i = 2*cos (theta n)*(1-cos (2*theta n)) := by
  have he := trace_slack (e-1) i
  rw [sub_add_cancel] at he
  simp only [dotProduct,massRow,sub_mul,add_mul,mul_assoc,sum_sub_distrib,sum_add_distrib,
    ← mul_sum,F.prod]
  simpa only [mul_assoc] using he

theorem trace_supported (hx : e ∈ F.block U) (hy : e+1 ∈ F.block U)
    (ht : t ∉ U) : F.massRow e t = 0 := by
  have he (a : Fin n) (ha : F.B a ⊆ U) : F.U a t = 0 := by
    by_contra hn
    exact ht (ha (F.mem_B.mpr hn))
  have hs : F.B (e-1) ⊆ F.A e := by simpa using F.B_right (e-1)
  rw [massRow,he _ (hs.trans (F.mem_block.mp hx)),
    he _ ((F.B_left _).trans (F.mem_block.mp hy)),
    he _ ((F.B_left _).trans (F.mem_block.mp hx))]
  ring

theorem trace_fixed (hx : e ∈ F.block U) (hy : e+1 ∈ F.block U)
    (he : e ∉ F.X) (he' : e+1 ∉ F.X) (g : F.Fixed U t) :
    F.massRow e t ≤ 0 := by
  obtain ⟨v,hv⟩ := F.push_exists g hx he
  obtain ⟨w,hw⟩ := F.push_exists g hy he'
  obtain ⟨c,hc,hcv⟩ := F.push_scales g hv
  obtain ⟨d',_,hdw⟩ := F.push_scales g hw
  have Hb : F.B e ⊆ U := (F.B_left e).trans (F.mem_block.mp hx)
  have Ha : F.B (e-1) ⊆ U := (show F.B (e-1) ⊆ F.A e by simpa using F.B_right (e-1)).trans
    (F.mem_block.mp hx)
  have Hc : F.B (e+1) ⊆ U := (F.B_left (e+1)).trans (F.mem_block.mp hy)
  have hpos : 0 < F.U e t :=
    (F.row_nonneg _ _).lt_of_ne (F.mem_B.mp (F.next_support hx hy g)).symm
  have hp : 0 < F.H v t := (F.nonneg _ _).lt_of_ne (fun e => hv.out (mem_active.mpr e.symm))
  have hq : 0 < F.H w t := (F.nonneg _ _).lt_of_ne (fun e => hw.out (mem_active.mpr e.symm))
  have z0 : slack n e e = 0 := (zero_at F.size).mpr (Or.inl rfl)
  have z1 : slack n (e-1) e = 0 := (zero_at F.size).mpr (Or.inr (sub_add_cancel _ _).symm)
  have z2 : slack n e (e+1) = 0 := (zero_at F.size).mpr (Or.inr rfl)
  have z3 : slack n (e+1) (e+1) = 0 := (zero_at F.size).mpr (Or.inl rfl)
  have h1 : slack n e v = F.U e t * F.H v t := by
    rw [F.transfer_slack g hv hcv Hb,z0,mul_zero,zero_add]
  have h2 : slack n e w = F.U e t * F.H w t := by
    rw [F.transfer_slack g hw hdw Hb,z2,mul_zero,zero_add]
  have h3 : slack n (e-1) v = F.U (e-1) t * F.H v t := by
    rw [F.transfer_slack g hv hcv Ha,z1,mul_zero,zero_add]
  have h4 : slack n (e+1) w = F.U (e+1) t * F.H w t := by
    rw [F.transfer_slack g hw hdw Hc,z3,mul_zero,zero_add]
  have h5 : ratio e w = F.U (e+1) t / F.U e t := by
    rw [ratio,h4,h2,mul_div_mul_right _ _ hq.ne']
  have h6 : 0 < slack n (e+1) e := by rw [defect];exact trace_pos F.size
  have hvp : 0 < slack n e v := h1.symm ▸ mul_pos hpos hp
  have hwp : 0 < slack n e w := h2.symm ▸ mul_pos hpos hq
  have hlt : ratio e w < ratio e v := by
    rw [h5,ratio,F.transfer_slack g hv hcv Hc,h1,div_lt_div_iff₀ hpos (mul_pos hpos hp)]
    have hs := mul_pos (mul_pos hc h6) hpos
    linarith
  have h := ratio_bound F.size hwp hvp hlt
  rw [h5,h3,h1,mul_div_mul_right _ _ hp.ne',← add_div,div_le_iff₀ hpos] at h
  exact sub_nonpos.mpr h

theorem four_points (h : F.Wide) (hu : U.card = d+1) (hx : e ∈ F.block U)
    (hy : e+1 ∈ F.block U) (he : e ∉ F.X) (he' : e+1 ∉ F.X) :
    4 ≤ (F.block U).card := by
  have hsub : (univ.filter (fun s => 0 < F.massRow e s)).image U.erase ⊆
      (F.block U).image F.A := by
    intro T hT
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hT
    have hp := (mem_filter.mp hs).2
    have hf : ¬∀ i ∈ F.block U, s ∈ F.A i :=
      fun h => hp.not_ge (F.trace_fixed hx hy he he' ⟨hu,h⟩)
    push Not at hf
    obtain ⟨i,hi,hni⟩ := hf
    have hm : s ∈ U := Classical.byContradiction fun e => hp.ne' (F.trace_supported hx hy e)
    refine mem_image.mpr ⟨i,hi,?_⟩
    refine eq_of_subset_of_card_le
      (fun _ h => mem_erase.mpr ⟨fun e => hni (e ▸ h),F.mem_block.mp hi h⟩) ?_
    have := card_erase_add_one hm
    rw [F.cols.1]
    omega
  have hinj : Set.InjOn U.erase (↑(univ.filter fun s => 0 < F.massRow e s) : Set (Fin r)) := by
    intro s hs t _ heq
    by_contra hn
    have hm : s ∈ U := Classical.byContradiction fun e => (mem_filter.mp hs).2.ne' (F.trace_supported hx hy e)
    have hmem : s ∈ U.erase t := mem_erase.mpr ⟨hn,hm⟩
    rw [← heq] at hmem
    exact notMem_erase _ _ hmem
  have hle := (card_le_card hsub).trans card_image_le
  rw [card_image_of_injOn hinj] at hle
  exact (h e).trans hle

end Restricted

end RankCompetition.NR01.Odd.Cubic
