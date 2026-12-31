import MatchMarked

noncomputable section
namespace PairLattice

variable {ι V : Type*} [Fintype ι] [LinearOrder ι]
    {h : V → ℤ} {b : V → V → ℤ}

theorem divisibility (d : Marked h b) (small : Fintype.card ι ≤ 20)
    {p : ℕ} [Fact p.Prime] {s : Finset (Match ι)} {f : Match ι → ℤ}
    (hz : ∀ x, (p:ℤ) ∣ ∑ q ∈ s, f q * integral h b x q) :
    ∀ q ∈ s, (p:ℤ) ∣ f q := by
  apply prime (test (dictionary d p) small) s f
  intro x
  have hu := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hz x)
  simpa only [Int.cast_sum,Int.cast_mul,reduce] using hu

theorem primitive (d : Marked h b) (small : Fintype.card ι ≤ 20)
    {m : ℕ} {s : Finset (Match ι)} {f : Match ι → ℤ}
    (no : ∀ p : ℕ, p.Prime → p ∣ m → ∃ q ∈ s, ¬ (p : ℤ) ∣ f q)
    (hz : ∀ x, (m:ℤ) ∣ ∑ q ∈ s, f q * integral h b x q) : m=1 := by
  by_contra! hn
  obtain ⟨p,hp,hm⟩ := Nat.exists_prime_and_dvd hn
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨q,hq,hf⟩ := no p hp hm
  apply hf
  exact divisibility d small (p := p) (s := s) (f := f)
    (fun x => dvd_trans (Int.natCast_dvd_natCast.mpr hm) (hz x)) q hq

end PairLattice
