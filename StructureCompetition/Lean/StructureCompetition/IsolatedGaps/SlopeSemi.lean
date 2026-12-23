module

public import StructureCompetition.IsolatedGaps.SlopeNeighborhood

/-! Semialgebraic formulas for the signed slope families and their ambient saturations. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module RealProjection Set
open scoped Polynomial
noncomputable section

variable {E : Type} [AddCommGroup E] [Module ℝ E] {P : ℝ → E → Prop}

lemma semi_signed (h : ∀ r, Semi (P r)) : Semi (fun x => ∃ r, Signed r ∧ P r x) := by
  refine ((h 1).or (h (-1))).congr ?_
  intro x
  simp only [Signed,or_and_right,exists_or,exists_eq_left]

lemma semi_magnitude (h : ∀ r, Semi (P r)) : Semi (fun x => ∃ r, Magnitude r ∧ P r x) := by
  refine ((h 1).or ((h 2).or (h 3))).congr ?_
  intro x
  simp only [Magnitude,or_and_right,exists_or,exists_eq_left]

theorem semi_moves : Semi (fun x => Moves 1 (value56 x)) := by
  have ht (α μ ν r : ℝ) : Semi (fun x => ∃ s, 0 < s ∧ |(1:ℝ)| < s^3 ∧
      FamilyEquation (value56 x) α μ (ν*r) s) := by
    have hs : IsPoly (fun x : Normal56 × ℝ => x.2) := PMap.snd.scalar
    have hy : Rows (fun x : Normal56 × ℝ => value56 x.1) :=
      (encode_rows .eight 1).pull PMap.fst
    have he : IsPoly (fun x : Normal56 × ℝ => defect ((value56 x.1).coeff 3)
        ((value56 x.1).coeff 4) ((value56 x.1).coeff 5) α μ (ν*r) x.2) :=
      (((hy 3).sub (((IsPoly.const α).mul hs).mul (hy 4))).sub
        (((IsPoly.const μ).mul (hs.pow 2)).mul (hy 5))).sub
        ((IsPoly.const _).mul (hs.pow 53))
    exact (hs.positive.and (((IsPoly.const _).lt (hs.pow 3)).and he.zero)).exists_vector
  refine (semi_signed (fun α => semi_signed (fun μ => semi_signed
    (fun ν => semi_magnitude (ht α μ ν))))).congr ?_
  intro x
  constructor
  · rintro ⟨α,ha,μ,hm,ν,hv,r,hr,s,hs,he,hf⟩
    exact ⟨α,μ,ν,r,s,ha,hm,hv,hr,hs,he,hf⟩
  rintro ⟨α,μ,ν,r,s,ha,hm,hv,hr,hs,he,hf⟩
  exact ⟨α,ha,μ,hm,ν,hv,r,hr,s,hs,he,hf⟩

lemma semi_extra : Semi extra56 := by
  have hh := (Semi.all_finset fourSlopes (p := fun t x => x ∉ fixedRegion t)
    (fun t _ => (fixedRegion_semi t).neg)).neg
  refine (hh.or semi_moves).congr ?_
  intro x
  simp only [extra56,not_forall,Classical.not_not,exists_prop]

theorem semi_slopes : Semi (fun x => x ∈ slopeSet) := by
  let T := VectorAt Level.eight.degree × Normal56
  have hh : Rows (fun x : T => value56 x.2) := (encode_rows .eight 1).pull PMap.snd
  have hd : Short (fun x : T => value56 x.2) :=
    ⟨56,fun x => (encode_head .eight 1 x.2).degree.le⟩
  have ht := semi_related hh hd (make_rows.pull PMap.fst) (make_short.pull Prod.fst)
  exact ((semi_extra.preimage PMap.snd).and ht).exists_vector

theorem semi_thick (l : Level) : Semi (fun x => x ∈ thick l) := by
  cases l
  · exact Semi.const False
  · exact Semi.const False
  exact semi_slopes

end

end StructureCompetition.IsolatedGaps
