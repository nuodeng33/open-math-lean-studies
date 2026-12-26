module

public import PairRows.Continuity

/-! All prefix entries are continuous without the fourth-gate determinant guard. -/
@[expose] public section
namespace MultiplicationBudget.ABCCommon
open Polynomial
noncomputable section

variable {α : Type*} [TopologicalSpace α] {p : α → Base}

lemma coeff_base (hp : Continuous p) (i : Fin 8) :
    Continuous (fun z => p z i) := (continuous_apply _).comp hp

lemma cont_L (hp : Continuous p) : ContRows (fun z => L (p z)) :=
  ((cont_fixed _).add ((cont_C (coeff_base hp 0)).mul (cont_fixed _))).add
    ((cont_C (coeff_base hp 1)).mul (cont_fixed _))

lemma cont_Lp (hp : Continuous p) : ContRows (fun z => Lp (p z)) :=
  ((cont_L hp).add ((cont_C (coeff_base hp 2)).mul (cont_fixed _))).add
    ((cont_C (coeff_base hp 3)).mul (cont_fixed _))

lemma cont_H (hp : Continuous p) : ContRows (fun z => H (p z)) :=
  ((cont_L hp).mul (cont_Lp hp)).add
    ((cont_C (coeff_base hp 4)).mul (cont_fixed _))

lemma cont_Ω (hp : Continuous p) : ContRows (fun z => Ω (p z)) :=
  (((cont_C (coeff_base hp 5)).mul ((cont_L hp).mul (cont_fixed _))).add
    ((cont_C (coeff_base hp 6)).mul ((cont_L hp).mul (cont_fixed _)))).add
      ((cont_C (coeff_base hp 7)).mul (cont_fixed _))

lemma cont_T (hp : Continuous p) : ContRows (fun z => T (p z)) :=
  ((cont_H hp).mul (cont_L hp)).sub (cont_Ω hp)

theorem L_top (p : Base) : (L p).Monic ∧ (L p).natDegree = 4 := by
  have lo : (C (p 0)*X^2 + C (p 1)*X).natDegree < 4 := by compute_degree!
  rw [L,quart,add_assoc]
  exact ⟨monic_X_pow_add (degree_le_natDegree.trans_lt (by exact_mod_cast lo)),
    by rw [natDegree_add_eq_left_of_natDegree_lt
      (by rw [natDegree_X_pow];exact lo),natDegree_X_pow]⟩

theorem T_top (p : Base) : (T p).Monic ∧ (T p).natDegree = 12 := by
  have h := (H_monic p).mul (L_top p).1
  have deg : (H p*L p).natDegree=12 := by
    rw [(H_monic p).natDegree_mul (L_top p).1,H_degree,(L_top p).2]
  have lo := omega_cap p
  have e := natDegree_sub_eq_left_of_natDegree_lt (show (Ω p).natDegree < (H p*L p).natDegree by omega)
  refine ⟨?_,e.trans deg⟩
  rw [Monic.def,←coeff_natDegree,T,e,coeff_sub,h.coeff_natDegree,
    coeff_eq_zero_of_natDegree_lt (show (Ω p).natDegree < (H p*L p).natDegree by omega),sub_zero]

end
end MultiplicationBudget.ABCCommon
