import RiverExact

namespace FieldShape
open Matrix
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem reversed_powers {t c : Box ι} (he : c*t=tᵀ*c) (i : ℕ) :
    c*t^i=(tᵀ)^i*c := by
  induction i with
  | zero => simp
  | succ i hi => rw [pow_succ,←mul_assoc,hi,mul_assoc,he,←mul_assoc,←pow_succ]

theorem right_power {t : Box ι} (hl : tᵀ*t=1) (i : ℕ) :
    (tᵀ)^i*t^i=1 := by
  induction i with
  | zero => simp
  | succ i hi =>
    rw [pow_succ,pow_succ' t,mul_assoc,←mul_assoc tᵀ t,hl,one_mul,hi]

theorem silent {t c : Box ι} {n : ℕ}
    (hl : tᵀ*t=1) (hn : Odd n) (ht : t^n=1)
    (hc : IsUnit c) (h : c*t=tᵀ*c) (i : ℕ) :
    c*t^i=t^i*c ↔ t^i=1 := by
  refine ⟨fun hq => ?_,fun hq => by rw [hq,mul_one,one_mul]⟩
  have hEq : t^i=(tᵀ)^i := hc.mul_left_inj.mp (hq.symm.trans (reversed_powers h i))
  have hs : (t^i)^2=1 := by rw [sq]; exact hEq.symm ▸ right_power hl i
  have hu : (t^i)^n=1 := by rw [←pow_mul,Nat.mul_comm,pow_mul,ht,one_pow]
  obtain ⟨k,rfl⟩ := hn
  rw [pow_succ,pow_mul,hs,one_pow,one_mul] at hu
  exact hu

theorem exact_circle {t c : Box ι} {n : ℕ}
    (hl : tᵀ*t=1) (hr : t*tᵀ=1) (hn : Odd n) (ht : t^n=1)
    {p : ℚ} (hp : p ≠ 0) (hc : IsUnit c) :
    (graphMatch p t c ↔ c*t=tᵀ*c) ∧
    (graphMatch p t c → ∀ i : ℕ, c*t^i=t^i*c ↔ t^i=1) :=
  ⟨⟨detect_spin hl hr hn ht hp,fun h => converse_spin hl hr h p⟩,
    fun he => silent hl hn ht hc (detect_spin hl hr hn ht hp he)⟩

end
end FieldShape
