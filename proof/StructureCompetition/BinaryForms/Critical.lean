module

public import StructureCompetition.BinaryForms.Square
public import Mathlib.Algebra.Polynomial.FieldDivision

/-! Exactly d distinct real critical directions, without any assumption that all critical points are contacts. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

variable {d e : ℕ} {P Q : ℝ[X]}

open Real

theorem LocalMaximum.simple_affine (hm : LocalMaximum d P) (hn : Nonconstant d P) (hd : 2≤d)
    (x : ℝ) : rootMultiplicity x (rotor d P) ≤ 1 :=
  (rootMultiplicity_le_iff (rotor_ne_zero hm.1 hn) _ _).mpr (hm.no_repeated_affine hn hd _)

theorem LocalMaximum.nodup (hm : LocalMaximum d P) (hn : Nonconstant d P) (hd : 2≤d) :
    (rotor d P).roots.Nodup := by
  rw [Multiset.nodup_iff_count_le_one]
  intro x
  rw [count_roots]
  exact hm.simple_affine hn hd x

theorem arctan_roots (h : Form d Q) (hne : Q≠0) :
    arctan '' (Q.roots.toFinset : Set ℝ) ⊆ directions d Q := by
  rintro _ ⟨x,hx,rfl⟩
  have he : Q.eval x=0 := (mem_roots hne).mp (Multiset.mem_toFinset.mp hx)
  refine ⟨Ioo_subset_Ioc_self (arctan_mem_Ioo _),?_⟩
  rw [trace_affine h (cos_arctan_pos _).ne',tan_arctan,he,mul_zero]

theorem all_directions (h : Form d Q) (hne : Q≠0) (hs : Q.Splits) (hn : Q.roots.Nodup)
    (hi : d≤Q.natDegree+1) : (directions d Q).ncard=d := by
  obtain ⟨hf,hc⟩ := direction_count h hne
  let S := arctan '' (Q.roots.toFinset : Set ℝ)
  have hsub : S ⊆ directions d Q := arctan_roots h hne
  have hm : S.ncard=Q.natDegree := by
    rw [show S=arctan '' (Q.roots.toFinset : Set ℝ) from rfl,
      Set.ncard_image_of_injective _ arctan_injective,Set.ncard_coe_finset,
      Multiset.toFinset_card_of_nodup hn,hs.natDegree_eq_card_roots]
  apply le_antisymm hc
  rcases (show Q.natDegree≤d from h).eq_or_lt with eq|ht
  · exact (hm.trans eq).symm.trans_le (Set.ncard_le_ncard hsub hf)
  have hv : π/2 ∈ directions d Q := ⟨vertical_mem,(vertical_value d Q).trans
      (coeff_eq_zero_of_natDegree_lt ht)⟩
  have hv' : π/2 ∉ S := by
    rintro ⟨x,_,e⟩
    exact (arctan_lt_pi_div_two x).ne e
  have he := Set.ncard_le_ncard (Set.insert_subset hv hsub) hf
  rw [Set.ncard_insert_of_notMem hv' (hf.subset hsub),hm] at he
  exact hi.trans he

theorem LocalMaximum.critical_count (hm : LocalMaximum d P) (hn : Nonconstant d P)
    (hd : 2≤d) : (critical d P).ncard=d :=
  all_directions hm.1.rotor (rotor_ne_zero hm.1 hn) (hm.real_split hn hd)
    (hm.nodup hn hd) (hm.vertical_simple hn hd)

theorem simple_vertical (h : Form d Q) (hne : Q≠0) (hv : Q.coeff d=0)
    (hi : d≤Q.natDegree+1) : traceForm d (rotor d Q) (π/2)≠0 := by
  have he : Q.natDegree<d := lt_of_le_of_ne h (fun e => by
    rw [←e,coeff_natDegree] at hv
    exact leadingCoeff_ne_zero.mpr hne hv)
  rw [vertical_value,rotor,coeff_add,coeff_derivative,h.coeff_zero (Nat.lt_succ_self d),
    zero_mul,zero_add]
  have h₁ : d=Q.natDegree+1 := by omega
  conv_lhs => rhs; rw [h₁]
  rw [coeff_X_mul,edge_coeff,coeff_natDegree]
  apply mul_ne_zero _ (leadingCoeff_ne_zero.mpr hne)
  exact sub_ne_zero.mpr (by exact_mod_cast he.ne)

theorem LocalMaximum.critical_simple (hm : LocalMaximum d P) (hn : Nonconstant d P)
    (hd : 2≤d) {t : ℝ} (ht : t∈critical d P) :
    traceForm d (rotor d (rotor d P)) t≠0 := by
  obtain ⟨⟨h₁,h₂⟩,hz⟩ := ht
  have ne := rotor_ne_zero hm.1 hn
  rcases h₂.eq_or_lt with rfl|he
  · rw [vertical_value] at hz
    exact simple_vertical hm.1.rotor ne hz (hm.vertical_simple hn hd)
  have hc := (cos_pos_of_mem_Ioo ⟨h₁,he⟩).ne'
  rw [trace_affine hm.1.rotor hc] at hz
  have hv := (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hc)
  have hq : (derivative (rotor d P)).eval (tan t)≠0 := fun e =>
    (hm.simple_affine hn hd _).not_gt ((one_lt_rootMultiplicity_iff_isRoot ne).mpr ⟨hv,e⟩)
  rw [trace_affine hm.1.rotor.rotor hc,rotor_eval,hv,mul_zero,sub_zero]
  exact mul_ne_zero (pow_ne_zero _ hc) (mul_ne_zero (by positivity) hq)

end
end StructureCompetition.BinaryForms
