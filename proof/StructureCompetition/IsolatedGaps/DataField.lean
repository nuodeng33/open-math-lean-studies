module

public import StructureCompetition.IsolatedGaps.Overshoot

/-! Recording a common parameter field including the entire normal prefix at no extra cost. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module
open scoped Polynomial
noncomputable section

variable {s : Finset ℝ} {z g : ℝ} {l : Level}

lemma code_known (s : Finset ℝ) (σ : Side) : σ.code ∈ scalars s := by
  cases σ
  · exact (scalars s).one_mem
  simpa only [Side.code,Nat.cast_ofNat] using (scalars s).natCast_mem 2

lemma third_known (s : Finset ℝ) (k : Option Side) : third k ∈ scalars s := by
  cases k
  · exact (scalars s).zero_mem
  exact (scalars s).one_mem

lemma known_X (s : Finset ℝ) : Known s X := by simpa using known_X_pow s 1

lemma chart_scalars (hz : z ∈ scalars s) (hg : g ∈ scalars s)
    (l : Level) (k : Option Side) :
    let P := chart l k z g
    P.d ∈ scalars s ∧ P.e ∈ scalars s ∧ P.h6 ∈ scalars s ∧ P.h5 ∈ scalars s ∧
      P.h4 ∈ scalars s ∧ P.h3 ∈ scalars s ∧ P.h2 ∈ scalars s ∧ P.h1 ∈ scalars s := by
  let F := scalars s
  have hk := F.natCast_mem l.k
  have hr := F.sub_mem hk F.one_mem
  cases k with
  | none =>
    exact ⟨F.div_mem hz hr,F.zero_mem,F.zero_mem,F.zero_mem,F.zero_mem,F.div_mem hg hk,
      F.zero_mem,F.zero_mem⟩
  | some σ =>
    have hv := F.add_mem (F.pow_mem hz 2) (code_known s σ)
    have hu : slopeU l z σ.code ∈ F := F.add_mem (F.mul_mem hk hz) (F.mul_mem hr hv)
    have hd : slopeD l z σ.code ∈ F :=
      F.sub_mem (F.mul_mem (F.neg_mem (F.add_mem hk F.one_mem)) hz) (F.mul_mem hk hv)
    have hw := F.add_mem hu (F.div_mem (F.sub_mem (F.sub_mem hg hz) (F.mul_mem hr hd)) hk)
    exact ⟨hd,F.neg_mem F.one_mem,hu,F.one_mem,F.zero_mem,hw,F.zero_mem,F.zero_mem⟩

def Specified (s : Finset ℝ) (P : Prefix) := Known s P.H ∧ Known s P.L

theorem chart_known (hz : z ∈ scalars s) (hg : g ∈ scalars s)
    (l : Level) (k : Option Side) : Specified s (chart l k z g) := by
  obtain ⟨hd,he,h₆,h₅,h₄,h₃,h₂,h₁⟩ := chart_scalars hz hg l k
  have hx := known_X s
  have x := known_X_pow s
  exact ⟨(x 8).add (((((((x 6).scale h₆).add ((x 5).scale h₅)).add ((x 4).scale h₄)).add
    ((x 3).scale h₃)).add ((x 2).scale h₂)).add (hx.scale h₁)),
    (x 4).add (((x 2).scale hd).add (hx.scale he))⟩

lemma header_known (hz : z ∈ scalars s) (l : Level) (k : Option Side) :
    Known s (header l z (third k)) :=
  ((known_X_pow s _).add ((known_X_pow s _).scale hz)).add
    ((known_X_pow s _).scale (third_known s k))

theorem data_field {b : ℝ[X]} (hb : Bare l b) (z : ℝ) :
    ∃ s : Finset ℝ, s.card ≤ (freeRows l).card + 1 ∧ z ∈ scalars s ∧ Known s b := by
  let s := recordRows {z} (freeRows l) b
  refine ⟨s,(record_size ..).trans (by simp [add_comm]),scalar_recorded
    (incl_record _ _ _ (Finset.mem_singleton_self z)),?_⟩
  intro j
  have hh := l.degree_pos
  by_cases hj : j < l.degree-3
  · by_cases hm : j ∈ rows l
    · rw [hb.2 j hm]
      exact (scalars s).zero_mem
    exact record_known _ _ (Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hj,hm⟩)
  have hh' := hb.1
  rw [coeff_eq_zero_of_natDegree_lt (by omega : b.natDegree < j)]
  exact (scalars s).zero_mem

end

end StructureCompetition.IsolatedGaps
