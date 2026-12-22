module

public import StructureCompetition.MomentComparison.Automatic

/-! Cost-preserving spectral reduction of a genuinely admissible map. -/
@[expose] public section
namespace StructureCompetition.MomentComparison
open Filter Topology Metric RealProjection
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

variable {U : Type*} [AddCommGroup U] [Module ℝ U]

variable {B : Set (Sym E →ₗ[ℝ] Sym F)} {Φ : Sym E →ₗ[ℝ] Sym F}
variable {K : Cone E} {L : Cone F}

def exactFamily (B : Set (Sym E →ₗ[ℝ] Sym F)) : Family E F :=
  {z | z.1 ∈ B ∧ z.2 = 0}

lemma exactFamily_semi (hb : Semi (fun z => z ∈ B)) :
    Semi (fun z => z ∈ exactFamily B) :=
  (hb.preimage PMap.fst).and PMap.snd.scalar.zero

lemma exactFamily_controlled (h : Admissible K L B) : Controlled K L (exactFamily B) := by
  rintro Φ b ⟨hΦ,hb⟩
  change b = 0 at hb
  rw [hb,Defect.zero_iff]
  exact h Φ hΦ

lemma psd_data {Z : Sym E} (hΦ : Φ ∈ B) (hz : PSD Z) :
    (Φ Z,(0:ℝ),mass Φ * tr Z) ∈ dataCone (exactFamily B) := by
  apply Realizes.mem (n := Module.finrank ℝ E)
  refine ⟨fun _ => Φ,fun _ => 0,value Z,axis Z,fun _ => ⟨hΦ,rfl⟩,PSD.iff.mp hz,
    (axis Z).norm_eq_one,?_,?_,?_⟩
  · have hh := congrArg Φ (spectral Z)
    simp only [diagonal,map_sum,map_smul] at hh
    exact hh
  · simp
  rw [← Finset.sum_mul]
  change _ = mass Φ * tr Z
  rw [tr_spectral,mul_comm]

lemma within_data {Y : Sym F} {C : ℝ} (h : Y ∈ within B C) :
    ∃ d ≤ C, (Y,(0:ℝ),d) ∈ dataCone (exactFamily B) := by
  obtain ⟨n,Φ,Z,ha,hz,hc,rfl⟩ := h
  have h' : ∑ i, (Φ i (Z i),(0:ℝ),mass (Φ i) * tr (Z i)) ∈ dataCone (exactFamily B) :=
    Conic.sum _ (fun i _ => psd_data (ha i) (hz i))
  refine ⟨_,hc,?_⟩
  convert h' using 1
  apply Prod.ext
  · rw [Prod.fst_sum]
  rw [Prod.snd_sum]
  exact Prod.ext (by rw [Prod.fst_sum]; simp) (by rw [Prod.snd_sum])

end

end StructureCompetition.MomentComparison
