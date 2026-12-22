module

public import StructureCompetition.BinaryForms.SineProduct

/-! Exact cosine product and the factorial bound for the omitted tail of first-half sine factors. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d m j r : ℕ}

def productCap (d r : ℕ) :=
  4*Real.sqrt d*(d/2:ℝ)^(r+1)/(Nat.factorial (r+1):ℝ)

theorem sine_lower (hd : 0<d) (hj : j≤d) :
    (2/(d:ℝ))*j≤2*|sin (j*step (2*d))| := by
  have hv := step_positive (show 0<2*d by omega)
  have hi := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hv.le).trans_eq (half_turn hd)
  have he := mul_le_sin (show 0≤j*step (2*d) by positivity) hi
  have hh : 2/π*((j:ℝ)*step (2*d))=j/d := by
    unfold step
    push_cast
    field_simp
  rw [hh] at he
  exact le_trans (by ring_nf;exact le_rfl : 2/(d:ℝ)*j≤2*(j/d:ℝ))
    (mul_le_mul_of_nonneg_left (he.trans (le_abs_self _)) (by norm_num))

theorem short_sines (hd : 0<d) (hr : r≤d) :
    (2/(d:ℝ))^r*(Nat.factorial r:ℝ)≤
      ∏ j∈Finset.Ico 1 (r+1), 2*|sin (j*step (2*d))| := by
  have hh := Finset.prod_le_prod₀ (s := Finset.Ico 1 (r+1))
    (f := fun j : ℕ => (2/(d:ℝ))*j) (g := fun j : ℕ => 2*|sin (j*step (2*d))|)
    (fun _ _ => by positivity)
    (fun _ hj => sine_lower hd ((Nat.le_of_lt_succ (Finset.mem_Ico.mp hj).2).trans hr))
  rw [Finset.prod_mul_distrib,Finset.prod_const,Nat.card_Ico,Nat.add_sub_cancel,
    ←Nat.cast_prod,Finset.prod_Ico_id_eq_factorial] at hh
  exact hh

theorem half_factorization (hd : 0<d) (hm : 2≤m) (hl : m≤d) :
    (∏ j∈Finset.Ico 1 (m-1), 2*|cos (j*step (2*d))|) *
      (∏ j∈Finset.Ico 1 (d-m+2), 2*|sin (j*step (2*d))|)=Real.sqrt d := by
  let f (j : ℕ) := 2*|sin (j*step (2*d))|
  have he : (∏ j∈Finset.Ico 1 (m-1), 2*|cos (j*step (2*d))|) =
      ∏ j∈Finset.Ico (d-m+2) d, f j := by
    have hr := Finset.prod_Ico_reflect f 1 (show m-1≤d+1 by omega)
    rw [show d+1-(m-1)=d-m+2 by omega,Nat.add_sub_cancel] at hr
    rw [←hr]
    refine Finset.prod_congr rfl (fun j hj => ?_)
    obtain ⟨_,hu⟩ := Finset.mem_Ico.mp hj
    unfold f
    rw [Nat.cast_sub (by omega : j≤d),sub_mul,half_turn hd,sin_pi_div_two_sub]
  rw [he,mul_comm,←sine_half hd]
  exact Finset.prod_Ico_consecutive f (by omega) (by omega)

theorem cosine_cap (hd : 0<d) (hm : 2≤m) (hl : m≤d) :
    4*(∏ j∈Finset.Ico 1 (m-1), 2*|cos (j*step (2*d))|)≤productCap d (d-m) := by
  have h := short_sines hd (by omega : d-m+1≤d)
  have he := mul_le_mul_of_nonneg_left h (Finset.prod_nonneg (s := Finset.Ico 1 (m-1))
    (f := fun j : ℕ => 2*|cos (j*step (2*d))|) (fun _ _ => by positivity))
  rw [half_factorization hd hm hl] at he
  have hp : (0:ℝ)<Nat.factorial (d-m+1) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [productCap,le_div_iff₀ hp]
  have hv := mul_le_mul_of_nonneg_right he
    (pow_nonneg (by positivity : (0:ℝ)≤d/2) (d-m+1))
  rw [mul_assoc,mul_comm (((2:ℝ)/d)^(d-m+1)),
    mul_assoc ((Nat.factorial (d-m+1)):ℝ),←mul_pow,
    show 2/(d:ℝ)*(d/2)=1 by field_simp,one_pow,mul_one] at hv
  linarith only [hv]

end
end StructureCompetition.BinaryForms
