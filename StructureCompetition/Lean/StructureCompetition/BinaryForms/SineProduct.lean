module

public import StructureCompetition.BinaryForms.ArcInterlace

/-! Differentiate the factored sine at zero and reflect its factors to obtain the exact half-turn product. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {m d : ℕ}

theorem positive_nodes (hm : 0<m) :
    (sites m 0).erase 0=(Finset.Ico 1 m).image (node m 0) := by
  ext t
  rw [Finset.mem_erase,sites,Finset.mem_image,Finset.mem_image]
  constructor
  · rintro ⟨hn,j,hj,rfl⟩
    have hv : j≠0 := fun e => hn (by rw [e,node_zero])
    exact ⟨j,Finset.mem_Ico.mpr ⟨by omega,Finset.mem_range.mp hj⟩,rfl⟩
  rintro ⟨j,hj,rfl⟩
  obtain ⟨hl,hr⟩ := Finset.mem_Ico.mp hj
  have ht : 0<node m 0 j := (node_zero m 0).symm.trans_lt (node_strict hm 0 hl)
  exact ⟨ht.ne',j,Finset.mem_range.mpr hr,rfl⟩

theorem sine_grid (hm : 0<m) : (∏ j∈Finset.Ico 1 m, 2*|sin (j*step m)|)=(m:ℝ) := by
  obtain ⟨c,hc,h⟩ := sine_split hm
  have hp : 0∈sites m 0 := by simpa only [node_zero] using node_mem hm 0
  have hd : HasDerivAt (fun t => sin (m*t)) m 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).const_mul (m:ℝ)).sin
  have hf : DifferentiableAt ℝ (kernelFactor (sites m 0)) 0 :=
    (trace_derivative (vanish_form _) _).differentiableAt
  have he := hd.unique ((hf.hasDerivAt.const_mul c).congr_of_eventuallyEq
    (Eventually.of_forall h))
  rw [kernel_at hp,positive_nodes hm,Finset.prod_image (node_strict hm 0).injective.injOn] at he
  have hv := congrArg abs he
  simp only [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m),hc,Finset.abs_prod,node,
    zero_add,zero_sub,sin_neg,abs_neg] at hv
  rw [Finset.prod_mul_distrib,Finset.prod_const,Nat.card_Ico]
  exact hv.symm

theorem half_turn (hd : 0<d) : d*step (2*d)=π/2 := by
  have h := turns (show 0<2*d by omega)
  push_cast at h
  linarith only [h]

theorem sine_half (hd : 0<d) :
    (∏ j∈Finset.Ico 1 d, 2*|sin (j*step (2*d))|)=Real.sqrt d := by
  let f := fun j : ℕ => 2*|sin (j*step (2*d))|
  have h₀ : f d=2 := by unfold f; rw [half_turn hd,sin_pi_div_two,abs_one,mul_one]
  have h₁ : 0<2*d := by omega
  have hs := Finset.prod_Ico_reflect f 1 (show d≤2*d+1 by omega)
  rw [show 2*d+1-d=d+1 by omega,Nat.add_sub_cancel] at hs
  have eq : ∏ j∈Finset.Ico 1 d, f (2*d-j)=∏ j∈Finset.Ico 1 d, f j := by
    refine Finset.prod_congr rfl (fun j hj => ?_)
    obtain ⟨_,h⟩ := Finset.mem_Ico.mp hj
    unfold f
    rw [Nat.cast_sub (by omega : j≤2*d),sub_mul,turns h₁,sin_pi_sub]
  have he : ∏ j∈Finset.Ico 1 (2*d), f j=↑(2*d:ℕ) := sine_grid h₁
  rw [←Finset.prod_Ico_consecutive f (show 1≤d+1 by omega)
    (show d+1≤2*d by omega),←hs,eq,Finset.prod_Ico_succ_top hd f,h₀,Nat.cast_mul,
    Nat.cast_ofNat] at he
  change ∏ j∈Finset.Ico 1 d, f j=_
  apply (sq_eq_sq₀ (Finset.prod_nonneg (fun _ _ => by unfold f;positivity))
    (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (by positivity)]
  linarith only [he]

end
end StructureCompetition.BinaryForms
