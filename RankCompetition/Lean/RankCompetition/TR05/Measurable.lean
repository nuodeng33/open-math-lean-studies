import RankCompetition.TR05.Geometry

/-!
Strict condition-number superlevels have semialgebraic membership tests,
even away from the generically identifiable locus. No single-valued
semialgebraic choice of an ordered inverse is needed.
-/

set_option autoImplicit false
noncomputable section

open StructureCompetition StructureCompetition.RealProjection
  StructureCompetition.SemiGeometry NLA.Statements.TR06
open Set MeasureTheory
open scoped ENNReal
namespace RankCompetition.TR05

variable {d r : ℕ} {n : Fin d → ℕ}

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

theorem psum {a : E → Fin r → Tensor n ℝ} (ha : PMap a) :
    PMap (fun x => ∑ i, a x i) :=
  PMap.sum _ (z := fun i x => a x i) (fun i _ => (PMap.proj i).comp ha)

theorem semi_decomposition {b : E → Tensor n ℝ} (hb : PMap b)
    {a : E → Fin r → Tensor n ℝ} (ha : PMap a) :
    Semi (fun x => Decomposition (b x) (a x)) := by
  have h₁ := Semi.all_finite (p:=fun i x => RankOne (a x i))
    (fun i => semi_rankOne ((PMap.proj i).comp ha))
  exact h₁.and (semi_tensor_eq (poly_entry (psum ha)) (poly_entry hb))

theorem poly_sq {ι : Type*} [Fintype ι] {a : E → EuclideanSpace ℝ ι}
    (ha : ∀ i, IsPoly (fun x => a x i)) :
    IsPoly (fun x => ‖a x‖ ^ 2) := by
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  exact IsPoly.sum _ (z:=fun i x => a x i ^ 2) fun i _ => (ha i).pow 2

theorem semi_quotient {a : E → Fin r → Tensor n ℝ} (ha : PMap a)
    {t : ℝ≥0∞} (ht : t ≠ ⊤) :
    Semi (fun x => (∑ i, a x i) ≠ 0 ∧
      t < ENNReal.ofReal (‖variation (a x)‖ / ‖∑ i, a x i‖)) := by
  have hs := psum ha
  have hden := (IsPoly.const (t.toReal ^ 2)).mul (poly_sq (poly_entry hs))
  have hnum := poly_sq (a:=fun x => variation (a x))
    fun i => poly_entry ((PMap.proj i.1).comp ha) i.2
  refine ((semi_nonzero hs).and (hden.lt hnum)).congr ?_
  intro x
  apply and_congr_right
  intro he
  rw [ENNReal.lt_ofReal_iff_toReal_lt ht, lt_div_iff₀ (norm_pos_iff.mpr he), ←mul_pow]
  exact sq_lt_sq₀ (by positivity) (norm_nonneg _)

theorem semi_superlevel (n : Fin d → ℕ) (r : ℕ) (t : ℝ≥0∞) :
    Semi (fun A : Tensor n ℝ => t < condition r A) := by
  by_cases ht : t = ⊤
  · exact (Semi.const False).congr (fun _ => by simp [ht])
  let X := (Tensor n ℝ × (Fin r → Tensor n ℝ)) × (Fin r → Tensor n ℝ)
  have ho : PMap (fun z : X => z.1.1) := PMap.fst.comp PMap.fst
  have hf : PMap (fun z : X => z.1.2) := PMap.snd.comp PMap.fst
  have hv : PMap (fun z : X => z.2) := PMap.snd
  have hp := Semi.all_finite (p:=fun i (z : X) => RankOneTangent (z.1.2 i) (z.2 i))
    fun i => semi_tangent ((PMap.proj i).comp hf) ((PMap.proj i).comp hv)
  have h := (semi_decomposition ho hf).and (hp.and (semi_quotient hv ht))
  refine h.exists_vector.exists_vector.congr ?_
  intro A
  rw [condition, lt_sSup_iff]
  constructor
  · rintro ⟨f,v,hf,hv,hne,hle⟩
    exact ⟨_,⟨f,v,hf,hv,hne,rfl⟩,hle⟩
  · rintro ⟨_,⟨f,v,hf,hv,hne,rfl⟩,hle⟩
    exact ⟨f,v,hf,hv,hne,hle⟩

theorem condition_measurable (n : Fin d → ℕ) (r : ℕ) :
    Measurable (condition (dims:=n) r) :=
  measurable_of_Ioi fun t => semi_measurableSet (semi_superlevel n r t)

theorem weight_measurable (n : Fin d → ℕ) (r : ℕ) :
    Measurable (fun A : Tensor n ℝ => condition r A * GaussianWeight A) :=
  (condition_measurable n r).mul (by unfold GaussianWeight; fun_prop)

end RankCompetition.TR05
