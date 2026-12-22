module

public import StructureCompetition.PencilSelection.Readings

/-!
# Exact observed rows of the limit flag

THREE-SHARED.md §2. The first five square coordinates suffice at
the explicit flag. Here the coordinates are computed by arbitrary
linear forms satisfying the moving table at its limiting value.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology ThreeShared
open scoped Polynomial
noncomputable section

variable {r : Reader}

theorem Reads.old_center (h : Reads origin r) (i : Label) {p : ℝ[X]} (hp : p ∈ V) :
    r i p = 0 := h.old i (by rwa [origin_v])

theorem Reads.center_cols (h : Reads origin r) (i : Label) :
    r i (T*L) = bit i .rowB ∧ r i (T*T) = bit i .rowM ∧
    r i (T*H) = bit i .rowA ∧ r i (T*X^2) = bit i .rowC ∧
    r i (T*X) = bit i .rowD ∧ r i (H*H) = bit i .rowP ∧
    r i (H*X^2) = bit i .rowI ∧ r i (H*X) = bit i .rowJ ∧
    r i (L*X^2) = bit i .rowX ∧ r i (L*X) = bit i .rowY ∧
    r i (X^3) = 0 := by
  have he := h.cols i
  rw [origin_q,← L_eq] at he
  exact he

theorem Reads.center_gauge (h : Reads origin r) : gauge origin r = centerGauge := by
  have hL : origin.q = L := origin_q.trans L_eq.symm
  have he : origin.h*origin.q = T := by rw [hL]; rfl
  have hq : origin.q*origin.q = H - L*X^2 - X^3 := by
    rw [origin_q,H_eq,L_eq]
    ring
  have hx (i : Label) : r i (origin.q*origin.q) = -bit i .rowX := by
    obtain ⟨_,_,_,_,_,_,_,_,hl,_,hc⟩ := h.center_cols i
    rw [hq,map_sub,map_sub,h.old_center i mem_H,hl,hc,zero_sub,sub_zero]
  simp [gauge,he,h.old_center _ mem_T,hx,centerGauge,bit]

theorem Reads.center_A (h : Reads origin r) (i : Label) :
    r i A = bit i .rowM - (1/4:ℝ)*(bit i .rowP + 2*bit i .rowI + 2*bit i .rowJ) := by
  obtain ⟨_,ht,_,_,_,hp,hi,hj,_,_,hc⟩ := h.center_cols i
  have he : R^2 = H*H + (H*X^2+H*X^2) + (H*X+H*X) + L + (X^3+X^3) + X^2 := by
    rw [R,L_eq]
    ring
  rw [A,map_sub,map_smul,smul_eq_mul,pow_two,he]
  simp only [map_add,ht,hp,hi,hj,hc,h.old_center i mem_L,h.old_center i mem_X2]
  ring

theorem Reads.center_G (h : Reads origin r) (i : Label) :
    r i G = bit i .rowA + bit i .rowC + bit i .rowD + bit i .rowX := by
  obtain ⟨_,_,ha,hc,hd,_,_,_,hx,_,_⟩ := h.center_cols i
  simp only [G,R,mul_add,map_add,ha,hc,hd,hx]

theorem Reads.center_trace (h : Reads origin r) {v : ℝ[X]} (hv : v ∈ V) (a b : ℝ) :
    trace r (v+C a*A+C b*G) = centerTrace a b (-(a/4)) := by
  simp only [trace,centerTrace,← smul_eq_C_mul,map_add,map_smul,smul_eq_mul,
    h.old_center _ hv,h.center_A,h.center_G]
  norm_num [bit]
  ring_nf
  simp

theorem Reads.trace_A (h : Reads origin r) :
    trace r A = centerTrace 1 0 (-(1/4)) := by
  simpa using h.center_trace V.zero_mem 1 0

theorem Reads.trace_G (h : Reads origin r) :
    trace r G = centerTrace 0 1 0 := by
  simpa using h.center_trace V.zero_mem 0 1

end
end StructureCompetition.PencilSelection
