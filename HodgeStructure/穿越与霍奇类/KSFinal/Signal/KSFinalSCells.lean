import KSFinalSNormalize

namespace KSFinal
noncomputable section
namespace Signal
open Forms


variable {I N : Type} [Fintype N] [DecidableEq N]
   (F : Family ℚ I (Square ℚ N)) (C : (Square ℚ N)ˣ)
   (hc : C.val.transpose = -C.val)
   (hf : ∀ i, (adjoint C hc).ρ (F.E i) = F.E i)
local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)

variable (B : TraceFrame F.Z (tr ℚ N) 4)

def cell (j : I) (p q : Port) (M : Module.End ℚ (Square ℚ N)) :=
  leave F C hc B j p*M*enter F C hc B j q

variable [DecidableEq I] [Fintype I] (hd : Fintype.card I = 9) (hn : Fintype.card N = 32)
include hf hd hn

theorem leave_mask (j : I) (p : Port) :
    leave F C hc B j p*lineMask (F.E j) (F.ν j)=leave F C hc B j p := by
  have he := commutes_mask F C hc hf hd hn j
    (background_equivariant F C hc hf j (ports_free F C hc B j p).2)
  have hh : lineMask (F.E j) (F.ν j)*reduce F C hc B j=reduce F C hc B j :=
    LinearMap.ext (outer_id F C hc hf B hd hn j)
  rw [← he,← leave_left F C hc hf B hd hn j p,← mul_assoc,hh]

theorem mask_enter (j : I) (p : Port) :
    lineMask (F.E j) (F.ν j)*enter F C hc B j p=enter F C hc B j p := by
  have he := commutes_mask F C hc hf hd hn j
    (background_equivariant F C hc hf j (ports_free F C hc B j p).1)
  have hh : reduce F C hc B j*lineMask (F.E j) (F.ν j)=reduce F C hc B j :=
    LinearMap.ext (right_id F C hc hf B j)
  rw [he,← enter_right F C hc hf B hd hn j p,mul_assoc,hh]

theorem cell_reduced (j : I) (p q : Port) (M : Module.End ℚ (Square ℚ N)) :
    reduce F C hc B j*cell F C hc B j p q M*reduce F C hc B j=cell F C hc B j p q M := by
  rw [cell,← mul_assoc,← mul_assoc,leave_left F C hc hf B hd hn,
    mul_assoc,enter_right F C hc hf B hd hn]

theorem cell_two (j : I) (p q : Port) (M : Module.End ℚ (Square ℚ N))
    (hm : M∈equivariant F j) :
    ∃ a b : ℚ, cell F C hc B j p q M =
      a • reduce F C hc B j + b • (eraseAxis F j).proj (tr ℚ N) := by
  let E := equivariant F j
  have ht := background_equivariant F C hc hf j
  have h : cell F C hc B j p q M∈E := E.mul_mem
    (E.mul_mem (ht (ports_free F C hc B j p).2) hm) (ht (ports_free F C hc B j q).1)
  have hh := normal F C hc hf hd hn B j _ h
  rwa [cell_reduced F C hc hf B hd hn] at hh

theorem detect (j : I) (M : Module.End ℚ (Square ℚ N)) :
    lineMask (F.E j) (F.ν j)*M*lineMask (F.E j) (F.ν j)∈F.zeroReads C hc j ↔
      ∀ p q, cell F C hc B j p q M∈F.zeroReads C hc j := by
  let A := F.zeroReads C hc j
  constructor
  · intro hm p q
    have h := A.mul_mem (A.mul_mem (ports_free F C hc B j p).2 hm) (ports_free F C hc B j q).1
    rw [← mul_assoc,← mul_assoc,leave_mask F C hc hf B hd hn,mul_assoc,
      mask_enter F C hc hf B hd hn] at h
    exact h
  intro hc'
  rw [← port_resolution F C hc hf B hd hn j,Finset.sum_mul,Finset.sum_mul]
  apply A.sum_mem
  intro p _
  rw [Finset.mul_sum]
  apply A.sum_mem
  intro q _
  have hh := A.mul_mem (A.mul_mem (ports_free F C hc B j p).1 (hc' p q))
    (ports_free F C hc B j q).2
  simpa only [cell,mul_assoc] using hh

theorem cell_unit (j : I) (p q r s : Port) (M : Module.End ℚ (Square ℚ N)) :
    cell F C hc B j p q (enter F C hc B j r*M*leave F C hc B j s)=
      if p=r ∧ q=s then reduce F C hc B j*M*reduce F C hc B j else 0 := by
  rw [cell,← mul_assoc,← mul_assoc,mul_assoc _ (leave F C hc B j s) _,
    port_pair F C hc hf B hd hn,port_pair F C hc hf B hd hn]
  by_cases hp : p=r <;> by_cases hq : q=s <;> simp [hp,hq,Ne.symm]

end Signal
end
end KSFinal
