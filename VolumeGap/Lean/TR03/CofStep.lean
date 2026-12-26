module

public import TR03.CofCut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03.Cof
open Matrix Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P Q : Sq ι} {C : Finset ι} {r : ℕ}
  {i : ι}

theorem energy_cut (h : Projection P) (hc : minor P {i} ≠ 0) (r : ℕ) :
    energy (r+1) P i = minor P {i} ^ 2 * layer r (residual P {i}) := by
  rw [energy,part_succ,layer,mul_sum]
  refine sum_congr rfl fun C _ => ?_
  by_cases hi : i ∈ C
  · rw [ite_eq_left hi,minor_avoids h hc (mem_singleton_self _) hi,zero_pow (by decide : 2 ≠ 0),
      mul_zero]
  rw [ite_eq_right hi,one_cut hc hi,mul_pow]

theorem col_cut (h : Projection P) (hc : minor P {i} ≠ 0) (hi : i ∉ C) (j : ι) :
    col P (insert i C) j = minor P {i} * col (residual P {i}) C j := by
  by_cases hj : j ∈ C
  · simp [col,hj]
  by_cases hij : i = j
  · subst j
    have hz := minor_avoids (S := insert i C) h hc (mem_singleton_self _) (mem_insert_self _ _)
    simp [col,hi,hz]
  have hn : i ∉ insert j C := by simp [hi,hij]
  simp only [col,mem_insert,ite_eq_right (show ¬ (j=i ∨ j∈C) by simp [hj,Ne.symm hij]),
    ite_eq_right hj]
  rw [insert_comm j i,one_cut hc hn]

theorem local_cut (h : Projection P) (hc : minor P {i} ≠ 0) (v : ι → ℝ) (r : ℕ) :
    localTotal (r+1) P v i = minor P {i} ^ 2 * total r (residual P {i}) v := by
  rw [localTotal,part_succ,total,mul_sum]
  refine sum_congr rfl fun C _ => ?_
  by_cases hi : i ∈ C
  · have hz : form (residual P {i}) v C = 0 := by
      refine sum_eq_zero fun j _ => ?_
      have hu := minor_avoids h hc (mem_singleton_self _) (show i ∈ insert j C from mem_insert_of_mem hi)
      simp [col,hu]
    rw [ite_eq_left hi,hz,zero_pow (by decide : 2 ≠ 0),mul_zero]
  rw [ite_eq_right hi,← mul_pow]
  congr 1
  rw [form,form,mul_sum]
  exact sum_congr rfl fun j _ => by rw [col_cut h hc hi,mul_left_comm]

omit [Fintype ι] in
theorem singleton_minor (P : Sq ι) (i : ι) : minor P {i} = P i i := by
  let j : ↥({i} : Finset ι) := ⟨i,mem_singleton_self i⟩
  let _ : Subsingleton (↥({i} : Finset ι)) :=
    ⟨fun a b => Subtype.ext ((mem_singleton.mp a.property).trans (mem_singleton.mp b.property).symm)⟩
  exact Matrix.det_eq_elem_of_subsingleton _ j

theorem energy_zero (h : Projection P) (hc : minor P {i} = 0) (r : ℕ) :
    energy r P i = 0 := by
  refine sum_eq_zero fun S _ => ?_
  by_cases hi : i ∈ S
  · simp only [ite_eq_left hi,show minor P S = 0 from
      singular_extension h.psd hc (singleton_subset_iff.mpr hi)]
    norm_num
  exact ite_eq_right hi

theorem total_fixed (h : Projection P) (ht : P.trace = (r:ℝ)+1)
    (he : ∀ x, P *ᵥ x = x → Q *ᵥ (fun j => (x j)^2) = (fun j => (x j)^2))
    (i : ι) (v : ι → ℝ) (t : ℝ) :
    localTotal r P (v - t • Q i) i = localTotal r P v i := by
  refine sum_congr rfl fun C hC => ?_
  by_cases hi : i ∈ C
  · obtain ⟨x,hx,hf⟩ := col_vector (C := C) h (by rw [(mem_powersetCard.mp hC).2,ht])
    have hu : Q *ᵥ col P C = col P C := by
      have hv : col P C = minor P C • (fun j => x j ^ 2) := funext hf
      rw [hv,Matrix.mulVec_smul,he x hx]
    have hz : Q i ⬝ᵥ col P C = 0 := by
      change (Q *ᵥ col P C) i = 0
      rw [hu,col,ite_eq_left hi]
    have hs : form P (v - t • Q i) C = form P v C := by
      change (v - t • Q i) ⬝ᵥ col P C = v ⬝ᵥ col P C
      rw [sub_dotProduct,smul_dotProduct,hz,smul_zero,sub_zero]
    simp only [hs]
  simp [hi]

omit [DecidableEq ι] in
theorem norm_adjust {v : ι → ℝ} (hq : Projection Q)
    (hv : normSq v = 1) (he : Q *ᵥ v = v) (i : ι) (t : ℝ) :
    normSq (v-t • Q i) = 1 - 2*t*v i + t^2*Q i i := by
  have hu : Q i ⬝ᵥ v = v i := congrFun he i
  rw [norm_dot,sub_dotProduct,dotProduct_sub,dotProduct_sub,smul_dotProduct,
    smul_dotProduct,dotProduct_smul,dotProduct_smul,← norm_dot,hv,dotProduct_comm v,hu,
    hq.row_sq]
  simp only [smul_eq_mul]
  ring

end TR03.Cof
