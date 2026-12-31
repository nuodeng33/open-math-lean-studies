import PCTop

namespace ParityCup

variable {n : ℕ} {M : Type*} [AddCommGroup M]

def PairTests (K : Set (Fin n → ℤ)) (h u : M) : Prop :=
  ∀ c ∈ K, ∀ j k : Fin n, j ≠ k →
    ∃ l : Fin n → M →+ ℤ, (l j h : ZMod 2) = 1 ∧ (l k h : ZMod 2) = 1 ∧
      (∀ i, i ≠ j → i ≠ k → l i h = 0 ∨ l i (h-u-u) = 0) ∧
      ∑ i, c i * l i h = 0

theorem pair_even {K : Set (Fin n → ℤ)} {h u : M} (tests : PairTests K h u)
    {c : Fin n → ℤ} (hc : c ∈ K) {j : Fin n} (hj : c j = 0) (k : Fin n) :
    2 ∣ c k := by
  by_cases he : j = k
  · rw [← he,hj]
    exact dvd_zero _
  obtain ⟨l,lj,lk,lo,hl⟩ := tests c hc j k he
  have h0 := congrArg (Int.castRingHom (ZMod 2)) hl
  rw [map_sum,map_zero] at h0
  have ht (i : Fin n) : (Int.castRingHom (ZMod 2)) (c i * l i h) =
      if i = k then (c k : ZMod 2) else 0 := by
    rw [map_mul,Int.coe_castRingHom]
    split
    · next e => rw [e,lk,mul_one]
    · next e =>
      by_cases a : i = j
      · rw [a,hj,Int.cast_zero,zero_mul]
      · rw [one_even (l i) h u (lo i a e),mul_zero]
  simp only [ht,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at h0
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0

theorem omitted {K : Set (Fin n → ℤ)} {h u : M} (tests : PairTests K h u)
    (sat : ∀ c, c+c ∈ K → c ∈ K)
    {c : Fin n → ℤ} (hc : c ∈ K) {j : Fin n} (hj : c j = 0) :
    c = 0 := by
  funext k
  change c k = 0
  induction hh : (c k).natAbs using Nat.strong_induction_on generalizing c with
  | ind m ih =>
    by_cases e : c k = 0
    · exact e
    choose b hb using pair_even tests hc hj
    have eq : b+b = c := by
      funext i
      rw [Pi.add_apply,hb,two_mul]
    have hK : b ∈ K := sat b (eq ▸ hc)
    have hbj : b j = 0 := by have := hb j; omega
    have hbk := hb k
    have lt : (b k).natAbs < m := by omega
    have := ih _ lt hK hbj rfl
    omega

end ParityCup