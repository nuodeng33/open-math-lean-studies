module

public import StructureCompetition.BinaryForms.DifferenceMVT

/-! Paired differences of an absolute power have a nonnegative exact mean-value representation. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {V : List ℝ} {ε : ℝ}

theorem paired_power (hd : 2*V.length≤d) (hv : ∀ v∈V, |v|≤ε) (x : ℝ) :
    ∃ y, |y-x|≤2*V.length*ε ∧
      paired V (absPower d) x =
        (d.descFactorial (2*V.length):ℝ)*V.prod^2*|y|^(d-2*V.length) := by
  induction V generalizing d x with
  | nil =>
    exact ⟨x,by simp,by simp [paired,absPower]⟩
  | cons v V ih =>
    rw [List.length_cons] at hd
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (by omega : 2≤d)
    rw [add_comm] at hk
    subst d
    have ht : |v|≤ε := hv _ List.mem_cons_self
    have hs (z) := paired_derivative (abs_power_first k) V z
    have hr (z) := paired_derivative (abs_power_second k) V z
    obtain ⟨u,hu,he⟩ := double_mvt hs hr v x
    obtain ⟨y,hy,hh⟩ := ih (by omega : 2*V.length≤k)
      (fun w hw => hv w (List.mem_cons_of_mem _ hw)) u
    refine ⟨y,?_,?_⟩
    · rw [List.length_cons,Nat.cast_add,Nat.cast_one]
      linarith only [hy,hu,ht,abs_sub_le y u x]
    simp only [paired]
    rw [he,paired_scale V (((k:ℝ)+2)*(k+1)) (absPower k),hh,List.length_cons,
      Nat.mul_succ,Nat.succ_descFactorial_succ,Nat.succ_descFactorial_succ,
      List.prod_cons,show k+2-(2*V.length+2)=k-2*V.length by omega]
    push_cast
    ring

theorem projection_nonnegative {U : List ℂ} (hd : 2*U.length≤d) (hU : ∀ v∈U, ‖v‖≤ε)
    (z : ℂ) (s : ℝ) :
    0≤paired U (fun w => |coordAt s w|^d) z := by
  change 0≤paired U (fun w => absPower d (coordAt s w)) z
  rw [paired_projection (f := absPower d)]
  have hv (v) (h : v∈U.map (coordAt s)) : |v|≤ε := by
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
    exact (coordAt_bound _ _).trans (hU _ hu)
  obtain ⟨_,_,he⟩ := paired_power (d := d) (by simpa using hd) hv (coordAt s z)
  rw [he]
  positivity

end
end StructureCompetition.BinaryForms
