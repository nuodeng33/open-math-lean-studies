module

public import StructureCompetition.IsolatedGaps.Charge

/-! Two affine scalars after both gates. The resulting 57 real coefficients are dependent. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module
open scoped Polynomial
noncomputable section

def affine (a b : ℝ) : ℝ[X] := C a * X + C b

lemma known_one (s : Finset ℝ) : Known s 1 := by simpa using known_X_pow s 0

lemma known_pow {s : Finset ℝ} {p : ℝ[X]} (hp : Known s p) (i : ℕ) : Known s (p^i) := by
  induction i with
  | zero => rw [pow_zero];exact known_one s
  | succ n ih => rw [pow_succ];exact ih.mul hp

lemma known_comp {s : Finset ℝ} {p q : ℝ[X]} (hp : Known s p) (hq : Known s q) :
    Known s (p.comp q) := by
  have he : p.comp q = ∑ i ∈ Finset.range (p.natDegree+1), C (p.coeff i) * q^i := by
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_self _)]
    simp only [sum_comp,mul_comp,C_comp,pow_comp,X_comp]
  rw [he]
  exact known_sum _ (fun i _ => (known_pow hq i).scale (hp _))

lemma known_affine {s : Finset ℝ} {a b : ℝ} (ha : a ∈ scalars s) (hb : b ∈ scalars s) :
    Known s (affine a b) := by
  have h : Known s (C b) := by simpa using (known_one s).scale hb
  exact ((known_X s).scale ha).add h

theorem field_dimension {n : ℕ} {s : Finset ℝ} {p : ℝ[X]}
    (hi : AlgebraicIndependent ℚ (fun i : Fin n => p.coeff i.val))
    (hp : Known s p) : n ≤ s.card := by
  let v (i : Fin n) := p.coeff i.val
  let M := AlgebraicIndependent.matroid ℚ ℝ
  have hv : M.Indep (Set.range v) := AlgebraicIndependent.matroid_indep_iff.mpr
    ((algebraicIndependent_subtype_range hi.injective).mpr hi)
  have he : Set.range v ⊆ M.closure (s : Set ℝ) := by
    unfold M
    rw [AlgebraicIndependent.matroid_closure_eq]
    rintro _ ⟨i,rfl⟩
    exact (Subalgebra.mem_algebraicClosure _ _).mpr (scalar_algebraic (hp i.val))
  have hd := M.eRk_mono he
  rw [M.eRk_closure_eq,hv.eRk_eq_encard,hi.injective.encard_range,
    ENat.card_eq_coe_fintype_card,Fintype.card_fin] at hd
  have hb := hd.trans (M.eRk_le_encard _)
  rw [Set.encard_coe_eq_coe_finsetCard] at hb
  exact_mod_cast hb

theorem affine_dependence {n : ℕ} {s : Finset ℝ} {p : ℝ[X]}
    (hp : Known s p) (hs : s.card+2 < n) (a b : ℝ) :
    ¬ AlgebraicIndependent ℚ (fun i : Fin n => (p.comp (affine a b)).coeff i.val) := by
  intro hi
  let t := insert a (insert b s)
  have ha : a ∈ scalars t := scalar_recorded (Finset.mem_insert_self ..)
  have hb : b ∈ scalars t := scalar_recorded (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
  have ht : s ⊆ t := (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
  have hh := field_dimension hi (known_comp (hp.mono ht) (known_affine ha hb))
  have he : t.card ≤ s.card+2 :=
    (Finset.card_insert_le ..).trans (Nat.add_le_add_right (Finset.card_insert_le ..) _)
  omega

theorem two_dependent {V W : Reg} {p : ℝ[X]} (hv : Prepared .six V)
    (hw : Program V 2 W) (hp : p ∈ W) (hd : p.natDegree = 56) (a b : ℝ) :
    ¬ AlgebraicIndependent ℚ (fun i : Fin 57 => (p.comp (affine a b)).coeff i.val) := by
  obtain ⟨s,hs,h⟩ := unrestricted_two hv hw hp hd
  exact affine_dependence hs (by omega) a b

end

end StructureCompetition.IsolatedGaps
