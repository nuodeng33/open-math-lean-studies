module
public import RootFiltration

/-! The coefficient in front of H^k can be met by adjusting just one
constant in the candidate degree-h root. -/
@[expose] public section
namespace MF25.ChapterSix.RootGeneral
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 4800

open Polynomial
open scoped Polynomial

namespace Frame
variable (a : Frame)

theorem shifted_power (k : ℕ) {U : ℝ[X]} (hu : U ∈ a.E) :
    ∃ b : ℝ, ∀ c : ℝ, a.FormAt k ((a.H + (U + C c))^(k+1)) 1
      (C ((k:ℝ)+1)*(U + C c) + C b) := by
  induction k with
  | zero =>
    refine ⟨0,fun c => ?_⟩
    simp only [Nat.cast_zero,zero_add,map_zero,map_one,one_mul,add_zero,pow_one]
    refine ⟨a.E.add_mem hu (a.constant c),Or.inl ?_⟩
    rw [pow_zero,one_mul,map_one,one_mul,sub_self]
  | succ k ih =>
    obtain ⟨b,hb⟩ := ih
    refine ⟨b+(((k:ℝ)+1)*U.coeff a.e)*U.coeff a.e,fun c => ?_⟩
    have hm := a.extend_form k (d:=1) (hb c) (a.E.add_mem hu (a.constant c))
    have ep : 0 < a.e := by have := a.size; omega
    have hc (r : ℝ) : (C r).coeff a.e = 0 :=
      coeff_eq_zero_of_natDegree_lt (by rw [natDegree_C];exact ep)
    rw [one_mul,map_one,one_mul,one_mul,←pow_succ] at hm
    simp only [coeff_add,coeff_C_mul,hc,add_zero] at hm
    convert hm using 1
    simp only [Nat.cast_succ,map_add,map_one]
    ring

theorem approximation {n : ℕ} (hn : 1 < n) {Y : ℝ[X]} (hy : Y ∈ a.level n)
    (hm : Y.coeff (n*a.h) = 1) :
    ∃ U ∈ a.E, (a.H+U).natDegree ≤ a.h ∧ (a.H+U).coeff a.h = 1 ∧
      Low ((n-1)*a.h) (Y-(a.H+U)^n) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  obtain ⟨r,A,hf⟩ := a.form k hy
  have hr := (a.leading k hf).symm.trans hm
  subst r
  let u := (k:ℝ)+1
  have hnz : u ≠ 0 := by unfold u; positivity
  let V := C (u⁻¹)*A
  have hv : V ∈ a.E := a.c_mul _ hf.1
  obtain ⟨b,hb⟩ := a.shifted_power k hv
  let c := -(u⁻¹*b)
  let U := V + C c
  have hu : U ∈ a.E := a.E.add_mem hv (a.constant _)
  have small : U.natDegree < a.h := by have := a.gap; have := a.cap _ hu; omega
  have eq : C u * U + C b = A := by
    unfold U V c
    rw [mul_add,←mul_assoc,←map_mul,mul_inv_cancel₀ hnz,map_one,one_mul,
      ←map_mul,mul_neg,←mul_assoc,mul_inv_cancel₀ hnz,one_mul,map_neg,add_assoc,neg_add_cancel,add_zero]
  have he : a.FormAt k ((a.H+U)^(k+1)) 1 (C u*U + C b) := hb c
  rw [eq] at he
  refine ⟨U,hu,(natDegree_add_le ..).trans (max_le a.height small.le),?_,?_⟩
  · rw [coeff_add,a.top,coeff_eq_zero_of_natDegree_lt small,add_zero]
  rw [Nat.succ_sub_one]
  simpa only [sub_sub_sub_cancel_right] using hf.2.sub he.2

end Frame
#print axioms Frame.approximation
end
end MF25.ChapterSix.RootGeneral
