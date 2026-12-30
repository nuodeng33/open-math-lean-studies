import SheetsReduction

namespace IntegralSheets
open Matrix Finset
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {L : Submodule ℤ (ι → ℤ)} {S : Submodule ℤ (Tab ι)}

theorem descend {N : ℕ}
    (bounds : ∀ v : ι → ℤ, (N : ℤ) • v ∈ L)
    (ok : ∀ t : ℕ, t ∣ N → accepts L S (t : ℤ))
    (n : ℕ) (hn : 0 < n) (a : ℕ) (ha : a*n=N)
    (C : Tab ι) (hs : Cᵀ = C) (hc : ∀ i, (a : ℤ) • C.col i ∈ L) :
    (a : ℤ) • C ∈ S := by
  induction n using Nat.strong_induction_on generalizing a C with
  | ind n ih =>
    have hg := ok a ⟨n,ha.symm⟩
    by_cases he : n=1
    · rw [he,mul_one] at ha
      have hm : ∀ i, (a : ℤ) • (1 : Tab ι).col i ∈ L := fun i => by
        rw [ha]
        exact bounds _
      simpa using regroup 1 C hs hg hm
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd he
    obtain ⟨B,R,hr,heq⟩ := step hp C hs
    have hB := columns_prod C B hc
    have hD := columns_prod _ (C*B)ᵀ (columns_prod _ C hB)
    have hR : ∀ i, ((a*p : ℕ) : ℤ) • R.col i ∈ L := by
      rw [Nat.cast_mul]
      exact pass hc hD heq
    have hnext : (a*p)*(n/p) = N := by
      rw [mul_assoc,Nat.mul_div_cancel' hd,ha]
    have hpos := Nat.div_pos (Nat.le_of_dvd hn hd) hp.pos
    have ht := ih (n/p) (Nat.div_lt_self hn hp.one_lt) hpos (a*p) hnext R hr hR
    rw [Nat.cast_mul,mul_smul,← heq] at ht
    have htotal := S.add_mem ht (regroup (C*B) C hs hg hB)
    rwa [←smul_add,sub_add_cancel] at htotal

theorem generate {N : ℕ} (hn : 0 < N)
    (bounds : ∀ v : ι → ℤ, (N : ℤ) • v ∈ L)
    (ok : ∀ t : ℕ, t ∣ N → accepts L S (t : ℤ))
    (C : Tab ι) (hs : Cᵀ = C) (hc : ∀ i, C.col i ∈ L) :
    C ∈ S := by
  simpa using descend bounds ok N hn 1 (one_mul N) C hs (by simpa using hc)

end
end IntegralSheets
