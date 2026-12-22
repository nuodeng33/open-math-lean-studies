module

public import StructureCompetition.BinaryMode.FrameEnergy

/-! Summing the weighted floor on the actual kernel, without assuming an optimal compression. -/

@[expose] public section

namespace StructureCompetition.BinaryMode
open TensorProduct Filter Topology Set Module
open scoped RealInnerProductSpace TensorProduct
noncomputable section

variable {m n k d : ℕ} {T : Tensor m n} {D : Tensor k n}

namespace SkewSet
variable (P : SkewSet (crossBlock T D) d)

theorem weighted_floor (hw : Whole T D) {c : ℝ} (hc : c≤1) (hp : ∀ i, 1-P.value i≤c)
    (hb : ∀ z, P.Free z → c*‖z‖^2 ≤ ‖joint T D z‖^2)
    {r : ℕ} {v : Fin r → Domain n} (hv : Orthonormal ℝ v) (hz : ∀ i, T (v i)=0) :
    P.cost+(r-2*(d:ℝ))*c ≤ energy D := by
  let a (i) := c-(1-P.value i)
  have ht (j) : c - ∑ i, a i*⟪P.low i,v j⟫^2 ≤ ‖D (v j)‖^2 := by
    have h := P.trace_floor hw hc hb (v j)
    rw [joint_sq,hz,norm_zero,hv.1,one_pow,mul_one,zero_pow (by decide : (2:ℕ)≠0),zero_add] at h
    exact h
  have hsum : ∑ j, ∑ i, a i*⟪P.low i,v j⟫^2 ≤ ∑ i, a i := by
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro i _
    rw [←Finset.mul_sum]
    apply mul_le_of_le_one_right (sub_nonneg.mpr (hp i))
    exact (bessel_sq_left hv _).trans_eq (by rw [P.frames.2.1.1,one_pow])
  have hcount : ∑ i, a i = 2*(d:ℝ)*c - P.cost := by
    unfold a cost
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,twins_card,nsmul_eq_mul]
    push_cast
    rfl
  have he := (Finset.sum_le_sum (fun j (_ : j∈Finset.univ) => ht j)).trans (energy_frame D hv)
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  rw [hcount] at hsum
  linarith only [he,hsum]

theorem ordinary_cost (hw : Whole T D) (hd : 0<d → 2*d+m≤2*n+1) :
    P.cost≤2*energy D := by
  by_cases h : 0<d
  · obtain ⟨r,v,hr,hv,hz⟩ := kernel_frame T
    rw [finrank_domain,finrank_vec] at hr
    have h' := hd h
    have hr' : 2*(d:ℝ)≤(r:ℝ)+1 := by exact_mod_cast (show 2*d≤r+1 by omega)
    have hh := P.weighted_floor hw (c := 1-P.τ) (sub_le_self _ P.pos)
      (fun i => sub_le_sub_left (P.lower_value i) 1) (fun _ => P.free_floor hw) hv hz
    linarith only [hh,P.cost_pair h,mul_le_mul_of_nonneg_right hr' (sub_nonneg.mpr P.upper)]
  have he : d=0 := by omega
  subst d
  have hz : P.cost=0 := by simp [cost,Twins]
  rw [hz]
  exact mul_nonneg (by norm_num) (energy_nonneg _)

theorem odd_cost (hw : Whole T D) (hd : n=2*d+1) (he : n=m) :
    P.cost ≤ energy D-1 := by
  obtain ⟨r,v,hr,hv,hz⟩ := kernel_frame T
  rw [finrank_domain,finrank_vec] at hr
  have hr' : 2*(d:ℝ)+1≤r := by exact_mod_cast (show 2*d+1≤r by omega)
  have hh := P.weighted_floor hw (c := 1) le_rfl
    (fun i => sub_le_self _ (P.nonneg i))
    (fun _ hf => by rw [one_mul,P.odd_residual hw hd hf]) hv hz
  linarith only [hh,hr']

end SkewSet

end
end StructureCompetition.BinaryMode
