module

public import StructureCompetition.PencilSelection.ProductReadings

/-!
# Reading a real centered reference pencil

ONE-DIRECTION-SHARED.md §§2–3. The mixed quartic-octic term is old at
the reference. The quartic square has the three signed residual
components. The two observed vectors agree with the tested ones.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

variable {P : Prefix} {l : Observers}

theorem Scans.base_cols (h : Scans P (reference P) l) (i : Channel) :
    l i (P.T*P.L) = light i .rb ∧ l i (P.T*P.T) = light i .rm ∧
    l i (P.T*P.H) = light i .ra ∧ l i (P.T*X^2) = light i .rc ∧
    l i (P.T*X) = light i .rd ∧ l i (P.H*P.H) = light i .rp ∧
    l i (P.H*X^2) = light i .ri ∧ l i (P.H*X) = light i .rj ∧
    l i (P.L*X^2) = light i .rx ∧ l i (P.L*X) = light i .ry ∧
    l i (X^3) = light i .rz := by
  have he := h.cols i
  rw [reference_axis,reference_fourth] at he
  exact he

theorem Scans.base_old (h : Scans P (reference P) l) (i : Channel)
    {p : ℝ[X]} (hp : p ∈ P.V) : l i p = 0 :=
  h.old i (by rwa [reference_v])

theorem Scans.base_square (h : Scans P (reference P) l) (i : Channel) :
    l i (P.L*P.L) = -(P.u*light i .rx+P.v*light i .ry+P.h*light i .rz) := by
  obtain ⟨_,_,_,_,_,_,_,_,hx,hy,hz⟩ := h.base_cols i
  have he := h.base_old i (U_le_V P (L_reduction P))
  simp only [Prefix.reduceL,Prefix.low,← smul_eq_C_mul,map_add,map_smul,smul_eq_mul,
    hx,hy,hz] at he
  rw [← pow_two]
  exact eq_neg_of_add_eq_zero_left he

theorem Scans.base_gauge (h : Scans P (reference P) l) :
    observingGauge P (reference P) l = centerReadings P := by
  have ht (i : Channel) : l i (P.H*P.L) = 0 := h.base_old i (T_mem P)
  rw [observingGauge,reference_fourth]
  simp [show (reference P).h=P.H from rfl,ht,h.base_square,light,centerReadings]

theorem Scans.member (h : Scans P (reference P) l) (m : ℝ) (u : Quad) (b : Rows) :
    observe l (C m*(P.T^2)+P.T*P.operand u+P.rows b) = memberReadings m u b := by
  apply observe_eq
  intro i
  obtain ⟨hb,hm,ha,hc,hd,hp,hi,hj,hx,hy,hz⟩ := h.base_cols i
  simp only [Prefix.operand,Prefix.rows,Prefix.low,pow_two P.T,pow_two P.H,mul_add]
  simp only [← smul_eq_C_mul,mul_smul_comm,map_add,map_smul,smul_eq_mul]
  rw [hm,ha,hb,hc,hd,hp,hi,hj,hx,hy,hz]
  simp only [memberReadings,readChannel]
  ring

theorem Scans.head (z : InBox) (h : Scans (seedPrefix z.val) (reference (seedPrefix z.val)) l) :
    observe l (seedA z.val) = headReadings z.val := by
  let P := seedPrefix z.val
  let u := seedOperand z.val 7
  let v := seedOperand z.val 11
  refine Eq.trans (h.eq ?_) (h.member 1 (addQuad u v) (productRows P u v))
  rw [map_one,one_mul,reference_v]
  have he := upper_reading P u v
  unfold u v P at he
  rw [seedOperand_eq,seedOperand_eq] at he
  exact he

theorem Scans.lower (z : InBox) (h : Scans (seedPrefix z.val) (reference (seedPrefix z.val)) l) :
    observe l (seedG z.val) = lowReadings z.val := by
  let P := seedPrefix z.val
  let a := seedShort z.val 16
  let b := seedShort z.val 23
  refine Eq.trans (h.eq ?_) (h.member 0 (a.cross P) (pencilRows P a b (slot 15 z.val)))
  rw [map_zero,zero_mul,zero_add,reference_v]
  exact lower_reading (seed_residue z.property).ne a b _

end
end StructureCompetition.PencilSelection
