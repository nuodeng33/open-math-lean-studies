module

public import StructureCompetition.PrefixFamilies.ContinuousRoot

/-! The actual leading coefficient and the monic change of coordinates on the exact-degree domain. -/
@[expose] public section
namespace StructureCompetition.PrefixFamilies
open Polynomial PencilSelection
open scoped Polynomial
noncomputable section

variable {s r : ℕ} {P : ℝ[X]} {A : Type*} [TopologicalSpace A]

def leading (x : domain r) := x.val (Fin.last r)
def normalizedTarget (x : domain r) := C (leading x)⁻¹ * polynomial x.val

theorem lead_ne (x : domain r) : leading x ≠ 0 := x.property

theorem normalized_spec (x : domain r) (hr : 0 < r) :
    (normalizedTarget x).Monic ∧ (normalizedTarget x).natDegree = r := by
  obtain ⟨d,_⟩ := polynomial_degree x.property
  have top : (polynomial x.val).coeff r = leading x := polynomial_coeff x.val (Fin.last r)
  rw [normalizedTarget,←top]
  exact monicAt_row d hr

theorem recover_target (x : domain r) :
    vector r (C (leading x)*normalizedTarget x) = x.val := by
  rw [normalizedTarget,←mul_assoc,←map_mul,mul_inv_cancel₀ (lead_ne x),map_one,one_mul]
  exact funext (polynomial_coeff _)

theorem normalized_continuous (r : ℕ) :
    RowContinuous (normalizedTarget (r:=r)) := by
  intro i
  simp only [normalizedTarget,coeff_C_mul]
  have head : Continuous (leading (r:=r)) :=
    (continuous_apply _).comp continuous_subtypeVal
  apply (head.inv₀ lead_ne).mul
  simp only [polynomial,finsetSum_coeff,coeff_C_mul]
  exact continuous_finsetSum _ (fun j _ =>
    ((continuous_apply j).comp continuous_subtypeVal).mul continuous_const)

theorem ordinary_point (d : P.natDegree = r) (mon : P.Monic) :
    ∃ x : domain r, normalizedTarget x = P := by
  have top : P.coeff r = 1 := by rw [←d,mon.coeff_natDegree]
  let x : domain r := ⟨vector r P,show P.coeff r ≠ 0 by rw [top];norm_num⟩
  have he : leading x = 1 := top
  refine ⟨x,?_⟩
  rw [normalizedTarget,he,inv_one,map_one,one_mul]
  ext i
  by_cases hi : i < r+1
  · exact polynomial_coeff x.val ⟨i,hi⟩
  have low := (polynomial_degree x.property).1
  rw [coeff_eq_zero_of_natDegree_lt (show (polynomial x.val).natDegree < i by omega),
    coeff_eq_zero_of_natDegree_lt (show P.natDegree < i by omega)]

theorem RowContinuous.constant {f : A → ℝ} (h : Continuous f) :
    RowContinuous (fun x => C (f x)) := by
  simpa only [pow_zero,mul_one] using RowContinuous.term h 0

theorem RowContinuous.dot_row {W : A → ℝ[X]} (h : RowContinuous W) (v : Parameters) :
    Continuous fun x => dot v (W x) :=
  ((continuous_const.mul (h 4)).add (continuous_const.mul (h 5))).add (continuous_const.mul (h 6))

theorem on_domain {Θ : Set Parameters} {j : ℕ} (S : Set (domain r)) (op : IsOpen S)
    (ne : S.Nonempty) (inside : ∀ x ∈ S, x.val ∈ image Θ j r) : hasOpen Θ j r := by
  have openImage : IsOpen (Subtype.val '' S) := (domain_open r).isOpenMap_subtypeVal S op
  exact (ne.image Subtype.val).mono (interior_maximal (Set.image_subset_iff.mpr inside) openImage)

end
end StructureCompetition.PrefixFamilies
