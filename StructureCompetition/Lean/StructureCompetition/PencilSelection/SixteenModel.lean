module

public import StructureCompetition.PencilSelection.SmallSerial

/-!
# A normal square model for any centered sixteen peak

PAIR-OBSTRUCTION.md §3. Normalize the two actual octic factors
separately. Their difference is an early vector, so the square
of their mean agrees with the sixteen modulo a centered octic.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def MonicBlock (k : ℕ) (p : ℝ[X]) :=
  p ∈ alignedRows k 0 ∧ p.coeff (4*k) = 1

structure SixteenModel (U V : Reg) (H S : ℝ[X]) : Prop where
  octic : MonicBlock 2 H
  top : MonicBlock 4 S
  old : U = augment early H
  peak : V = augment U S
  square : S-H*H ∈ alignedRows 2 0

variable {U V : Reg} {H S p q : ℝ[X]} {k : ℕ}

theorem MonicBlock.degree (h : MonicBlock k p) : p.natDegree = 4*k :=
  natDegree_eq_of_le_of_coeff_ne_zero (aligned_iff.mp h.1).1 (h.2.trans_ne one_ne_zero)

theorem MonicBlock.next (h : MonicBlock k p) : p.coeff (4*k-1) = 0 := by
  simpa only [mul_zero,zero_mul] using (aligned_iff.mp h.1).2

theorem MonicBlock.monic (h : MonicBlock k p) : p.Monic :=
  monic_of_natDegree_le_of_coeff_eq_one _ h.degree.le h.2

theorem monicAt_product (hp : p.natDegree ≤ 8) (hq : q.natDegree ≤ 8) :
    monicAt 16 (p*q) = monicAt 8 p * monicAt 8 q := by
  rw [monicAt,monicAt,monicAt,show 16=8+8 from rfl,coeff_mul_add_eq_of_natDegree_le hp hq,
    mul_inv,map_mul]
  ring

theorem FastFour.mean_octic (M : FastFour V) (ht : M.T.height = 16)
    (hz : M.slope = 0) : ∃ H, SixteenModel M.third V H (monicAt 16 M.T.gen) := by
  have hh := M.pattern.2.2.2.2 ht
  have hl := M.pattern.2.2.1 hh
  have he := M.second_eq hl hz
  have hu : M.third ≤ alignedRows 2 0 := by rw [← hz]; exact M.third_aligned hh
  have hv : V ≤ alignedRows 4 0 := by rw [← hz]; exact M.fourth_sixteen ht
  have da := M.H.bound _ M.T.left
  have db := M.H.bound _ M.T.right
  have hsum := M.T.sum
  have hpa : M.T.p.natDegree = 8 := by omega
  have hpb : M.T.q.natDegree = 8 := by omega
  let p := monicAt 8 M.T.p
  let q := monicAt 8 M.T.q
  let H := C (1/2:ℝ)*(p+q)
  let S := monicAt 16 M.T.gen
  have hp : p ∈ M.third := mul_C_mem _ M.T.left
  have hq : q ∈ M.third := mul_C_mem _ M.T.right
  have hp' : p.coeff 8 = 1 := (aligned_normalize (hu M.T.left) hpa (by decide)).2
  have hq' : q.coeff 8 = 1 := (aligned_normalize (hu M.T.right) hpb (by decide)).2
  have hm : H ∈ M.third := mul_C_mem _ (M.third.add_mem hp hq)
  have h₈ : H.coeff 8 = 1 := by rw [show H = _ from rfl,coeff_C_mul,coeff_add,hp',hq'];norm_num
  have ho : MonicBlock 2 H := ⟨hu hm,h₈⟩
  have hs : MonicBlock 4 S := aligned_normalize (hv M.T.self) ht (by decide)
  have hr : p-q ∈ M.second := by
    apply (M.H.drop (M.third.sub_mem hp hq)).resolve_right
    intro e
    have h₁ : (p-q).coeff 8 = 0 := by rw [coeff_sub,hp',hq',sub_self]
    have hd : (p-q).natDegree = 8 := e.trans hh
    have hn : p-q ≠ 0 := by intro h; simp [h] at hd
    rw [← hd,coeff_natDegree] at h₁
    exact leadingCoeff_ne_zero.mpr hn h₁
  have hrs : p-q ∈ alignedRows 1 0 := by rwa [aligned_one,← he]
  have ht' : M.third = augment M.second M.H.gen := M.H.last
  have ha : H ∈ augment M.second M.H.gen := ht' ▸ hm
  have hx := replace_column M.L.bound ha (show M.L.height < H.natDegree by
    rw [hl,ho.degree];decide)
  have h₄ : V = augment M.third M.T.gen := M.T.last
  refine ⟨H,ho,hs,ht'.trans (hx.trans (congrArg (fun W => augment W H) he)),
    h₄.trans (monicAt_span M.third ht (by decide)),?_⟩
  have heq : S = p*q := monicAt_product hpa.le hpb.le
  change S-H*H ∈ alignedRows 2 0
  rw [heq]
  convert mul_C_mem (-1/4) (aligned_mul (i := 1) (j := 1) (by decide) (by decide) hrs hrs) using 1
  unfold H
  rw [show C (-1/4:ℝ) = -(C (1/2:ℝ))^2 by rw [← map_pow,← map_neg];norm_num]
  have hc : C (1/2:ℝ)*(2:ℝ[X]) = 1 := by rw [← map_ofNat C,←map_mul];norm_num
  linear_combination (p*q)*(1+2*C (1/2:ℝ))*(-hc)

end
end StructureCompetition.PencilSelection
