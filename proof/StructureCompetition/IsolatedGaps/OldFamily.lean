module

public import StructureCompetition.IsolatedGaps.Output

/-! The old spaces and the complete starting readouts vary semialgebraically. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module RealProjection
open scoped Polynomial
noncomputable section

variable {E : Type} [AddCommGroup E] [Module ℝ E] {P : E → Prefix} {z g : E → ℝ}

lemma var_early : VariableReg (fun _ : E => early) := by
  have hh : VariableReg (fun _ : E => ℝ ∙ (1:ℝ[X])) := by
    simpa only [augment,bot_sup_eq] using
      (VariableReg.extend (V := fun _ : E => ⊥) (p := fun _ => 1) variable_zero (Rows.fixed 1) (Short.fixed 1))
  have hi : VariableReg (fun _ : E => initial) :=
    VariableReg.extend hh (Rows.fixed X) (Short.fixed X)
  have h₂ : VariableReg (fun _ : E => first) :=
    VariableReg.extend hi (Rows.fixed _) (Short.fixed _)
  exact VariableReg.extend h₂ (Rows.fixed _) (Short.fixed _)

theorem var_old (l : Level) (hh : Rows (fun x => (P x).H)) (hl : Rows (fun x => (P x).L)) :
    VariableReg (fun x => old (P x) l) := by
  have dh : Short (fun x => (P x).H) := ⟨8,fun x => (degree_H _).le⟩
  have dt : Short (fun x => (P x).T) := ⟨12,fun x => (degree_T _).le⟩
  have ht : Rows (fun x => (P x).T) := hh.mul hl
  have hu : VariableReg (fun x => (P x).U) := VariableReg.extend var_early hh dh
  have hv : VariableReg (fun x => (P x).V) := VariableReg.extend hu ht dt
  have h₅ : VariableReg (fun x => old (P x) .six) :=
    VariableReg.extend hv (ht.mul hh) (dt.mul dh)
  have h₆ : VariableReg (fun x => old (P x) .seven) :=
    VariableReg.extend h₅ (ht.mul ht) (dt.mul dt)
  cases l
  · exact h₅
  · exact h₆
  exact VariableReg.extend h₆ ((ht.mul ht).mul (ht.mul hh)) ((dt.mul dt).mul (dt.mul dh))

lemma chart_rows (l : Level) (k : Option Side) (hz : IsPoly z) (hg : IsPoly g) :
    Rows (fun x => (chart l k (z x) (g x)).H) ∧ Rows (fun x => (chart l k (z x) (g x)).L) := by
  cases k with
  | some σ => exact prefix_rows l σ.code hz hg
  | none =>
    have hd : IsPoly (fun x => z x / (l.k-1:ℝ)) := by
      simp only [div_eq_mul_inv]
      exact hz.mul (.const _)
    have hw : IsPoly (fun x => g x / (l.k:ℝ)) := by
      simp only [div_eq_mul_inv]
      exact hg.mul (.const _)
    exact ⟨(Rows.fixed (X^8)).add ((((Rows.fixed (C 0 * X^6+C 0 * X^5+C 0 * X^4)).add
      ((Rows.fixed (X^3)).scale hw)).add (Rows.fixed (C 0 * X^2))).add (Rows.fixed (C 0 * X))),
      (Rows.fixed (X^4)).add (((Rows.fixed (X^2)).scale hd).add (Rows.fixed (C 0 * X)))⟩

def candidate (l : Level) (k : Option Side) (x : Space l) := state l k x.1 (make x.2)

theorem candidate_bounded (l : Level) (k : Option Side) (x : Space l) :
    bounded (candidate l k x) l.degree :=
  bounded_augment (bounded_mono (old_bounded _ _) (by have := cap_gap l;omega))
    (encode_head l (third k) x).degree.le

theorem var_candidate (l : Level) (k : Option Side) : VariableReg (candidate l k) := by
  let Q (x : Space l) := chart l k x.1 (fifth l x)
  obtain ⟨hh,hl⟩ := chart_rows l k PMap.fst.scalar (fifth_poly l)
  have hv : VariableReg (fun x => old (Q x) l) := var_old (P := Q) l hh hl
  exact VariableReg.extend hv (encode_rows l (third k))
    ⟨l.degree,fun x => (encode_head _ _ x).degree.le⟩

end

end StructureCompetition.IsolatedGaps
