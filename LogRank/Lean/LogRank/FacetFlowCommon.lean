module

public import LogRank.FacetFlowMean
public import LogRank.FacetFlowTravel

/-! Use the two matching labels only after fixing both dyadic parameters. -/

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

variable {d g n : ℕ} {M : Y → Matrix H (Fin n) ℝ} {N : Y → Matrix L (Fin n) ℝ}
    {r : Y → ℝ}

theorem Job.common (h : Job K s x y z T F) (hb : Pulse.Budget d e g K)
    (hH : Fintype.card H ≤ K^e) (hZ : Fintype.card Z ≤ K^e)
    (ht : U ⊆ T) (hu : U.Nonempty) (hl : Pair.live K F x y z U p) :
    ∃ V ⊆ U, V.Nonempty ∧ log ((U.card:ℝ) / V.card) ≤ (K:ℝ)^27001 ∧
    ∃ (n : ℕ) (a : ℝ) (M : Y → Matrix H (Fin n) ℝ) (N : Y → Matrix L (Fin n) ℝ)
      (r : Y → ℝ), 0 < n ∧ s ≤ 16*a ∧
      (∀ i ∈ V, Good K (p.act F (z i)) n a (M i) (N i) (r i)) ∧
      a^2 / (K:ℝ)^8 ≤ Graft.Score F (family V p.C M) (family V p.D N) := by
  obtain ⟨W,hw,hn,hc,j,b,M',N',ρ,hj,hg⟩ := h.fiber ht hu hl
  obtain ⟨i,hi⟩ := hn
  have g₀ := hg i hi
  have hx := hl.bound (hw hi)
  have he := read_op p.hw p.hr (hx.1.trans (by norm_num)) (hx.2.trans (by norm_num))
    (by have := g₀.pos; positivity) (h.signed i (ht (hw hi))) g₀.top
  have h₁ : 1 ≤ (K:ℝ) := by have := h.real; linarith
  have hlo := g₀.lo.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ h₁ (by decide : 1207 ≤ 1210)) g₀.pos.le)
  obtain ⟨V,hv,hn',hc',hs⟩ := Pulse.coherent (B := fun i => board F (z i))
    (F := M') (G := N') (ρ := ρ) hb hj g₀.count g₀.pos hlo (by linarith only [g₀.hi])
    hH hZ (show W.Nonempty from ⟨i,hi⟩) h.hf p.hc p.hd
    (fun j hj => h.unit j (ht (hw hj))) (fun _ _ => rfl)
    (fun i hi => (hg i hi).massU) (fun i hi => (hg i hi).massV)
    (fun i hi => (hg i hi).rho) (fun i hi => (hg i hi).pair) (fun i hi => (hg i hi).opA)
  refine ⟨V,hv.trans hw,hn',?_,j,b,M',N',ρ,hj,?_,fun i hi => hg i (hv hi),?_⟩
  · exact (log_cost hu ⟨i,hi⟩ hn' hc hc').trans
      (cost_steps (by have := h.real; linarith) (by decide) (by decide))
  · linarith only [he]
  · exact hs.trans_eq (family_score _ _ _ _ _ _)

end LogRank.FacetFlow
