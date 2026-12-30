import CrestSharp

namespace LocalArity
open Polynomial
noncomputable section

def enough (h n : ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (z : ι → ℤ[X]), localRows (relations z (law h)) n = relations z (law h)

theorem signed_cost {h : ℕ} (hh : 0 < h) (r : ℕ) :
    enough h (r+2) ↔ below h r := by
  constructor
  · intro he p hp h2
    by_contra! hn
    have hd := (hp.pow_dvd_iff_le_factorization hh.ne').mpr (show r+1 ≤ h.factorization p by omega)
    obtain ⟨q,hq⟩ := hd
    have hq0 : 0 < q := by
      by_contra! hz
      rw [Nat.eq_zero_of_le_zero hz,mul_zero] at hq
      omega
    rw [mul_comm] at hq
    obtain ⟨ht,hf⟩ := signed_lower hp (hp.odd_of_ne_two h2) (Nat.succ_pos r) hq0 hq 0
    rw [he] at hf
    exact hf ht
  · exact fun hb _ _ z => signed_upper hh hb z

theorem no_single {h : ℕ} (hh : 0 < h) : ¬enough h 1 := by
  intro he
  obtain ⟨ht,hf⟩ := small_lower hh
  rw [he] at hf
  exact hf ht

theorem unavoidable {h p n q : ℕ} (hp : p.Prime) (ho : Odd p) (hn : 0 < n)
    (hq : 0 < q) (hh : h = q * p^n) (a : ℤ[X])
    (ha : ∀ (ι : Type) [Fintype ι] (z : ι → ℤ[X]), a ∈ multipliers (relations z (law h)) (n+1)) :
    a ∈ stair p q := by
  let w := opposite (bench p q n 0)
  have he := (signed_lower hp ho hn hq hh 0).1
  have hv := (relations w (law h)).smul_mem a he
  have hb := (benchmark_read hp ho hn hq hh 0 hv).mp (ha _ w _ he)
  simpa [row] using hb

end
end LocalArity
