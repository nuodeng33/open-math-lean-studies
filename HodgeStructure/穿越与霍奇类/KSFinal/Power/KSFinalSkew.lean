import KSFinalNondeg
import KSFinalActAlt

open CliffordAlgebra
namespace KSFinal
noncomputable section

variable {K M N : Type*} [Field K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {Q : QuadraticForm K M} {Q' : QuadraticForm K N}


/-- An auxiliary bilinear form on the even regular module. -/
def pairing (h : even Q) : LinearMap.BilinForm K (even Q) :=
  LinearMap.mk₂ K (fun x y => regularTrace Q (reverse x.val * y.val * h.val))
    (fun _ _ _ => by rw [Subalgebra.coe_add,map_add,add_mul,add_mul,map_add])
    (fun _ _ _ => by rw [Subalgebra.coe_smul,map_smul,smul_mul_assoc,smul_mul_assoc,map_smul])
    (fun _ _ _ => by rw [Subalgebra.coe_add,mul_add,add_mul,map_add])
    (fun _ _ _ => by rw [Subalgebra.coe_smul,mul_smul_comm,smul_mul_assoc,map_smul])

theorem pairing_val (h x y : even Q) :
    pairing h x y = regularTrace Q (reverse x.val * y.val * h.val) := rfl

theorem pairing_spin (h : even Q) (g : spinGroup Q) (x y : even Q) :
    pairing h (leftAction g x) (leftAction g y) = pairing h x y := by
  have hg : reverse g.val * g.val = 1 := by
    have hh := spinGroup.coe_star_mul_self g
    rw [CliffordAlgebra.star_def, involute_eq_of_mem_even (spinGroup.mem_even g.property)] at hh
    exact hh
  rw [pairing_val, pairing_val,leftAction_apply,leftAction_apply,reverse.map_mul]
  simp only [mul_assoc]
  rw [← mul_assoc (reverse g.val),hg,one_mul]

theorem rev_even (x : even Q) : reverse x.val ∈ even Q :=
  (reverse_mem_evenOdd_iff Q).mpr x.property

variable {n : ℕ} (B : Frame Q n) [Invertible (2:K)]

include B in
theorem pairing_skew (h : even Q) (hh : reverse h.val = -h.val) (x y : even Q) :
    pairing h x y = -(pairing h y x) := by
  let z : even Q := ⟨reverse x.val * y.val * h.val, (even Q).mul_mem
    ((even Q).mul_mem (rev_even x) y.property) h.property⟩
  have he := B.trace_reverse z
  change regularTrace Q (reverse (reverse x.val * y.val * h.val)) = _ at he
  rw [reverse.map_mul,reverse.map_mul,reverse_reverse,hh,neg_mul,map_neg,
    regularTrace_cyclic] at he
  exact he.symm

include B in
theorem pairing_alt (h : even Q) (hh : reverse h.val = -h.val) :
    (pairing h).IsAlt := by
  intro x
  have hx : (2:K) • pairing h x x = 0 := by
    rw [two_smul]
    exact (congrArg (· + pairing h x x) (pairing_skew B h hh x x)).trans (neg_add_cancel _)
  exact (smul_eq_zero.mp hx).resolve_left (Invertible.ne_zero _)

include B in
theorem pairing_nondegenerate [CharZero K] (h : even Q) (hu : IsUnit h.val)
    (hh : reverse h.val = -h.val) : (pairing h).Nondegenerate := by
  have hl (x : even Q) (hx : ∀ y, pairing h x y = 0) : x = 0 := by
    let z : even Q := ⟨h.val * reverse x.val, (even Q).mul_mem h.property (rev_even x)⟩
    have hz : z = 0 := by
      apply B.trace_nondegenerate
      intro y
      change regularTrace Q (y.val * (h.val * reverse x.val)) = 0
      rw [← mul_assoc,regularTrace_cyclic,← mul_assoc]
      exact hx y
    have hzero : reverse x.val = 0 :=
      hu.mul_left_cancel ((congrArg Subtype.val hz).trans (mul_zero _).symm)
    exact Subtype.ext (reverse_involutive.injective (hzero.trans (map_zero _).symm))
  exact ⟨hl,fun x hx => hl x (fun y => by rw [pairing_skew B h hh, hx, neg_zero])⟩

theorem pairing_selfadjoint (h : even Q) (u : M) (hu : h.val * ι Q u = ι Q u * h.val)
    (v : M) (x y : even Q) : pairing h (act Q u v x) y = pairing h x (act Q u v y) := by
  rw [pairing_val,pairing_val,act_val,act_val,reverse.map_mul,reverse.map_mul,
    reverse_ι,reverse_ι]
  simp only [mul_assoc]
  rw [regularTrace_cyclic (ι Q u)]
  simp only [mul_assoc,hu]

end
end KSFinal
