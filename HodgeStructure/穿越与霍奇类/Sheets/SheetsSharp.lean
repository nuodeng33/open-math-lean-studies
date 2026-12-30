import SheetsProbe

namespace IntegralSheets
open Matrix Finset
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {L : Submodule ℤ (ι → ℤ)} {v : ι → ℤ}

omit [DecidableEq ι] in
theorem minimal {t d : ℕ} (ht : 0 < t) (hp : period L v = t)
    (ha : (d : ℤ) • ((t : ℤ) • square v) ∈ exactly L 1) : t ∣ d := by
  obtain ⟨M,hm⟩ := make_frame L
  have hv : (t : ℤ) • v ∈ L := divides.mp (dvd_of_eq hp)
  obtain ⟨x,hx⟩ := (hm.2 _).mp hv
  have hc := factor_on_frame hm hx ha
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p e hp' he
  rcases e.eq_zero_or_pos with h0|h0
  · simp [h0]
  have hd := dvd_trans (dvd_pow_self p h0.ne') he
  obtain ⟨i,hi⟩ := indivisible hm ht hp hx hp' hd
  have hg : p.Coprime (x i).natAbs := hp'.coprime_iff_not_dvd.mpr
    (fun h => hi (Int.natCast_dvd.mpr h))
  have hi' := hc i
  rw [Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,←pow_two] at hi'
  exact ((hg.pow_left e).pow_right 2).dvd_of_dvd_mul_right (dvd_trans he hi')

omit [DecidableEq ι] in
theorem sharp (ht : 0 < period L v) :
    obstruction L ((period L v : ℤ) • square v) = period L v := by
  apply Nat.dvd_antisymm
  · exact multiple.mpr (cap (receives L _ _ (dvd_refl _) _ (exact_time L v)))
  · exact minimal ht rfl (multiple.mp (dvd_refl _))

theorem universal_limit {N k : ℕ} (hN : 0 < N)
    (bounds : ∀ v : ι → ℤ, (N : ℤ) • v ∈ L) (hk : 0 < k) :
    payable L k = plane L ↔ ∀ v : ι → ℤ, (pulse k : ℤ) • v ∈ L := by
  rw [shared L hk]
  refine ⟨?_,fun h => fill L (pulse k) (Nat.pos_of_ne_zero (live k)) h⟩
  intro h v
  have ht := Nat.pos_of_dvd_of_pos (divides.mpr (bounds v)) hN
  have hc : (period L v : ℤ) • square v ∈ exactly L (pulse k) := by
    rw [h]
    exact on_plane L _ _ (exact_time L v)
  have hp := ((membership (Nat.pos_of_ne_zero (live k)) _).mp hc).2
  rwa [sharp ht,divides] at hp

end
end IntegralSheets
