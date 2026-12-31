import BettiPowerRaw
noncomputable section
namespace BettiPower
open Real

variable {I J : Type*} [Fintype I] [Fintype J] (F : J → I → ℝ)


variable [Nonempty I] [Nonempty J]

theorem threshold_upper (hf : Strong F) (i : I) {ε : ℝ} (he : 0 < ε) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ t > T,
      Attain F i t (-(dim I+dim J-ε)*t) := by
  obtain ⟨T,hT,hu⟩ := large_denominator F hf i (half_pos he)
  refine ⟨max T (2/ε),hT.trans (le_max_left _ _),?_⟩
  intro t ht
  have h := (div_lt_iff₀ he).mp ((le_max_right _ _).trans_lt ht)
  exact attain_mono F (hu t ((le_max_left _ _).trans_lt ht)) (by linarith)

theorem threshold_lower (hf : Strong F) (i : I) {ε : ℝ} (he : 0 < ε) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ t > T,
      ¬ Attain F i t (-(dim I+dim J+ε)*t) := by
  obtain ⟨T,hT,h⟩ := saturation F hf he
  refine ⟨T,hT,?_⟩
  rintro t ht ⟨q,hq,hb,p,hp⟩
  have nt : 0 < t := hT.trans_lt ht
  have hne : q ≠ 0 := by
    intro hz
    exact hq.ne (by rw [hz]; rfl)
  have hpos : (0:ℝ) < q i := by exact_mod_cast hq
  have hcap := hb i
  rw [abs_of_pos hpos] at hcap
  have hr : ∀ j, |gap F q p j| < exp (1-(dim I+ε)*t) := by
    intro j
    calc
      _ < exp (-(dim I+dim J+ε)*t) * q i := (div_lt_iff₀ hpos).mp (hp j)
      _ ≤ exp (-(dim I+dim J+ε)*t) * exp (dim J*t) :=
        mul_le_mul_of_nonneg_left hcap (exp_pos _).le
      _ < _ := by rw [← exp_add,exp_lt_exp]; linarith
  have hw : ∀ j, |gap F q p j| ≤ exp (1-dim I*t) :=
    fun j => (hr j).le.trans (exp_le_exp.mpr (by linarith [mul_pos nt he]))
  obtain ⟨j⟩ := ‹Nonempty J›
  exact (hr j).asymm ((h t ht q hne hb p hw).2 j)

/-- For every sufficiently large real t let the height budget be exp(v*t).
The distinguished positive denominator may be any designated input.
The two bounds give the exponent 1+w/v, with w inputs and v outputs. -/
theorem exact_rate (hf : Strong F) (i : I) {ε : ℝ} (he : 0 < ε) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ t > T,
      Attain F i t (-(dim I+dim J-ε)*t) ∧
      ¬ Attain F i t (-(dim I+dim J+ε)*t) := by
  obtain ⟨T,hT,hu⟩ := threshold_upper F hf i he
  obtain ⟨S,_,hl⟩ := threshold_lower F hf i he
  exact ⟨max T S,hT.trans (le_max_left _ _),fun t h =>
    ⟨hu t ((le_max_left _ _).trans_lt h),hl t ((le_max_right _ _).trans_lt h)⟩⟩

end BettiPower
