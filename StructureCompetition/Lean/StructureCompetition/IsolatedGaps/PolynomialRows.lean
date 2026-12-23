module

public import StructureCompetition.IsolatedGaps.TargetDrops

/-! Coordinatewise polynomial dependence for the entire source-to-target map. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module RealProjection
open scoped Polynomial
noncomputable section

variable {E : Type} [AddCommGroup E] [Module ℝ E] {P : E → Prefix}

lemma basis_rows (hp : Rows (fun x => (P x).H)) (i : ℕ) :
    Rows (fun x => basisU (P x) i) := by
  unfold basisU
  split_ifs <;> first | exact hp | exact Rows.fixed _

lemma d_rows (hp : Rows (fun x => (P x).H)) (i : Fin 12) :
    Rows (fun x => dColumn (P x) i) := by
  unfold dColumn
  split_ifs <;> first | exact basis_rows hp _ | exact Rows.fixed _

lemma w_rows (l : Level) (hp : Rows (fun x => (P x).H))
    (ht : Rows (fun x => (P x).T)) (i : Fin 12) :
    Rows (fun x => wColumn l (P x) i) := by
  unfold wColumn
  split_ifs <;> first | exact basis_rows hp _ | exact hp.mul ht | exact ht.mul ht | exact Rows.fixed _

lemma combined_rows {A : E → Fin 12 → ℝ[X]} {v : E → Twelve}
    (h : ∀ i, Rows (fun x => A x i)) (hv : PMap v) :
    Rows (fun x => combination (A x) (v x)) := by
  simp only [combination,smul_eq_C_mul]
  exact Rows.sum _ (f := fun i x => C (v x i)*A x i)
    (fun i _ => (h i).scale (((PMap.proj i).comp hv).scalar))

lemma promoted_rows (l : Level) (σ : Side) : Rows (promoted l σ) := by
  let P (x : ParamSpace l) := chosenP l σ x.1
  obtain ⟨he,hu⟩ := prefix_rows l σ.code PMap.fst.scalar (fifth_poly l)
  have hh : Rows (fun x => (P x).H) := he.pull PMap.fst
  have ht : Rows (fun x => (P x).T) := hh.mul (hu.pull PMap.fst)
  have hd : Rows (fun x => initialD (P x)) :=
    ht.add ((Rows.fixed (1+X+C 2*X^2+X^4)).add hh)
  have hf : Rows (fun x => factor (P x) x.2) :=
    hd.add (combined_rows (A := fun x => dColumn (P x)) (d_rows hh) PMap.snd)
  have hw : Rows (fun x => extraRead l (P x) x.2) :=
    combined_rows (A := fun x => wColumn l (P x)) (w_rows l hh ht) PMap.snd
  exact (((encode_rows l 1).pull PMap.fst).mul hf).add hw

lemma decoded_tail_rows {Y : E → ℝ[X]} (hy : Rows Y) (m : Level) (i : Fin (m.degree-3)) :
    IsPoly (fun x => (decode m (Y x)).2 i) :=
  (hy.sub (Rows.head m (hy _) (hy _))) _

end

end StructureCompetition.IsolatedGaps
