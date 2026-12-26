module

public import RankCompetition.NR01.TransferClassification
public import RankCompetition.NR01.TransferPoles

/-! An exact response-set formulation of the original problem.
One linear reflection with r feedback coordinates has the specified
outputs at unit input if and only if the slack matrix factors at width r. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real
open scoped Classical

namespace RankCompetition.NR01.Transfer.Feedback
open RankCompetition.NR01.Odd Odd.Gon

variable {n r : ℕ} {R : Mirror r} {h u v : ℝ}

def Spectrum (R : Mirror r) (n : ℕ) :=
  ∀ h u v : ℝ, Out R 1 h u v ↔ AtVertex n h u v ∨ AtSide n h u v ∨ AtPole h u v

lemma Realizes.vertex_out (hr : Realizes R n) (ha : AtVertex n h u v) :
    Out R 1 h u v := by
  obtain ⟨rfl,i,rfl,rfl⟩ := ha
  have hh := (hr.1 i).scale (by norm_num : (0:ℝ) ≤ 2⁻¹)
  norm_num at hh
  convert hh using 1 <;> ring

lemma Realizes.side_out (hr : Realizes R n) (ha : AtSide n h u v) :
    Out R 1 h u v := by
  obtain ⟨rfl,i,rfl,rfl⟩ := ha
  let t := cos (theta n)^2+1
  have ht : 0 < t := by unfold t;positivity
  have hh := (hr.2 i).scale (inv_pos.mpr ht).le
  rw [show t⁻¹ * (cos (theta n)^2+1) = 1 from inv_mul_cancel₀ ht.ne'] at hh
  convert hh using 1 <;> unfold t <;> ring

theorem Realizes.spectrum (hr : Realizes R n) (hn : 3 ≤ n) : Spectrum R n := by
  intro h u v
  refine ⟨hr.classify hn,?_⟩
  rintro (ha|ha|⟨h₀,rfl,rfl⟩)
  · exact hr.vertex_out ha
  · exact hr.side_out ha
  rcases h₀ with rfl|rfl
  · exact (hr.1.poles hn).1
  exact (hr.1.poles hn).2

lemma Spectrum.realizes (hr : Spectrum R n) : Realizes R n := by
  constructor
  · intro i
    have hh := (hr _ _ _).mpr (Or.inl (show AtVertex n 0 (cos (ray i)) (sin (ray i))
      from ⟨rfl,i,rfl,rfl⟩))
    simpa using hh.scale (by norm_num : (0:ℝ) ≤ 2)
  intro i
  let c := cos (theta n)
  let t := c^2+1
  have h : AtSide n ((c^2-1)/t) (2*c/t*cos (axis i)) (2*c/t*sin (axis i)) :=
    ⟨rfl,i,rfl,rfl⟩
  have ht : 0 < t := by unfold t; positivity
  have hh := ((hr _ _ _).mpr (Or.inr (Or.inl h))).scale ht.le
  rw [mul_one,mul_div_cancel₀ _ ht.ne',← mul_assoc,mul_div_cancel₀ _ ht.ne',
    ← mul_assoc,mul_div_cancel₀ _ ht.ne',mul_assoc,mul_assoc] at hh
  exact hh

theorem spectrum_iff (hn : 3 ≤ n) :
    Factors (slack n) r ↔ ∃ R : Mirror r, Spectrum R n := by
  rw [realization_iff hn]
  exact exists_congr fun _ => ⟨fun h => h.spectrum hn,fun h => h.realizes⟩

end RankCompetition.NR01.Transfer.Feedback
