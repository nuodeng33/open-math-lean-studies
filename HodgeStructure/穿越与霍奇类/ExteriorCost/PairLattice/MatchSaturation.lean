import MatchGram

namespace PairLattice

variable {ι V : Type*} [Fintype ι] [LinearOrder ι]
    {h : V → ℤ} {b : V → V → ℤ}

theorem saturated (d : Marked h b) (small : Fintype.card ι ≤ 20)
    {m : ℕ} {s : Finset (Match ι)} {f : Match ι → ℤ}
    (pos : 0 < m)
    (hz : ∀ x, (m:ℤ) ∣ ∑ q ∈ s, f q * integral h b x q) :
    ∀ q ∈ s, (m:ℤ) ∣ f q := by
  induction m using Nat.strong_induction_on generalizing f with
  | ind m ih =>
    by_cases eq : m=1
    · subst m; simp
    obtain ⟨p,hp,hpm⟩ := Nat.exists_prime_and_dvd eq
    have : Fact p.Prime := ⟨hp⟩
    have hd := divisibility d small (p:=p) (f:=f) (s:=s)
      (fun x => dvd_trans (Int.natCast_dvd_natCast.mpr hpm) (hz x))
    obtain ⟨r,rfl⟩ := hpm
    have hr := Nat.pos_of_mul_pos_left pos
    have lt : r < p*r := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hr
    let g q := f q / p
    have fb (q) (hq : q ∈ s) : f q=(p:ℤ)*g q := (Int.mul_ediv_cancel' (hd q hq)).symm
    have cancel (x) : (r:ℤ) ∣ ∑ q ∈ s, g q * integral h b x q := by
      obtain ⟨w,hw⟩ := hz x
      refine ⟨w,?_⟩
      apply mul_left_cancel₀ (Int.natCast_ne_zero.mpr hp.ne_zero)
      rw [Finset.mul_sum,←mul_assoc,←Int.natCast_mul,←hw]
      exact Finset.sum_congr rfl (fun q hq => by rw [←mul_assoc,←fb q hq])
    have hu := ih r lt hr cancel
    intro q hq
    obtain ⟨w,hw⟩ := hu q hq
    exact ⟨w,by rw [fb q hq,hw,Int.natCast_mul,mul_assoc]⟩

theorem exact_k3 (d : ℤ) (small : Fintype.card ι ≤ 20)
    {m : ℕ} {s : Finset (Match ι)} {f : Match ι → ℤ}
    (pos : 0 < m)
    (hz : ∀ x, (m:ℤ) ∣ ∑ q ∈ s, f q * integral (polar d) gram x q) :
    ∀ q ∈ s, (m:ℤ) ∣ f q :=
  saturated (standard d) small pos hz

end PairLattice
