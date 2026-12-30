import TraversalArithmetic.Half

namespace TraversalArithmetic
open Finset

def orbit (j : ℕ) : Input 2 := ⟨5^j, by have h := five_mod_four j; omega⟩

def quotientWave (k j : ℕ) (i : Fin (2^k)) : ℤ :=
  ↑(baseOdd k i * 5^j / Modulus k : ℕ)

theorem orbit_split (j : ℕ) : (5:ℤ)^j = 1 + 2 * ↑(5^j/2 : ℕ) := by
  have h := five_mod_four j
  have he : (5:ℕ)^j = 1 + 2 * (5^j/2) := by omega
  exact_mod_cast he

theorem floor_identity (k j : ℕ) (i : Fin (2^k)) :
    halfWave k (orbit j) i + 2 * halfSize k * quotientWave k j i =
      5^j * halfWave k (orbit 0) i + 2 * halfSize k * ↑(5^j/2 : ℕ) := by
  have hx := congrArg (Nat.cast (R:=ℤ))
    (Nat.mod_add_div (baseOdd k i * 5^j) (Modulus k))
  rw [Nat.cast_add,Nat.cast_mul,size_eq, Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hx
  simp only [halfWave,orbit,quotientWave,pow_zero,mul_one,Nat.mod_eq_of_lt (base_lt k i)]
  calc
    _ = ↑(baseOdd k i)*5^j - halfSize k := by rw [← hx]; ring
    _ = _ := by rw [orbit_split j]; ring

theorem floor_read (k j : ℕ) (z : Fin (2^k) → ℤ) :
    reading z (halfWave k (orbit j)) + 2 * halfSize k * reading z (quotientWave k j) =
      5^j * reading z (halfWave k (orbit 0)) +
        (2 * halfSize k * ↑(5^j/2 : ℕ)) * ∑ i, z i := by
  unfold reading
  rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  calc
    _ = z i * (halfWave k (orbit j) i + 2 * halfSize k * quotientWave k j i) := by ring
    _ = _ := by rw [floor_identity]; ring

theorem even_coefficients {k : ℕ} (z : Fin (2^k) → ℤ) (v : Input 2 → ℤ)
    (h : ∀ t, reading z (halfWave k t) = 2*halfSize k*v t)
    (hv : ∀ t, v t%2=0) : ∀ i, z i%2=0 := by
  have hz : (↑(∑ i, z i : ℤ) : Bit)=0 := by
    have hh := congrArg (Int.cast (R:=Bit)) (h (orbit 0))
    unfold reading at hh
    rw [Int.cast_sum,Int.cast_mul,Int.cast_mul,Int.cast_ofNat,show (2:Bit)=0 by decide,
        zero_mul,zero_mul] at hh
    rw [Int.cast_sum]
    refine (sum_congr rfl ?_).trans hh
    intro i _
    rw [Int.cast_mul,bit_coefficient (x:=halfWave k (orbit 0) i) (by have he:=half_odd k (orbit 0) i; omega),mul_one]
  have hc (j : ℕ) :
      ∑ i, (z i : Bit)*Column k (baseOdd k i) j=0 := by
    have he := floor_read k j z
    rw [h,h] at he
    have hq : reading z (quotientWave k j) =
       5^j*v (orbit 0) + ↑(5^j/2 : ℕ) * (∑ i, z i) - v (orbit j) := by
      apply mul_left_cancel₀ (show 2 * halfSize k ≠ 0 by have hs := halfSize_pos k; omega)
      calc
        _ = 5^j * (2 * halfSize k * v (orbit 0)) +
              2 * halfSize k * ↑(5^j/2 : ℕ) * (∑ i, z i) - 2 * halfSize k * v (orbit j) :=
           eq_sub_of_add_eq' he
        _ = _ := by ring
    have h₀ := congrArg (Int.cast (R:=Bit)) hq
    rw [Int.cast_sub,Int.cast_add,Int.cast_mul, Int.cast_mul,hz,
      (bit_lift _).mpr (hv _), (bit_lift _).mpr (hv _),mul_zero,mul_zero,add_zero,sub_zero] at h₀
    simpa only [reading,Int.cast_sum, Int.cast_mul,quotientWave,Column,Int.cast_natCast] using h₀
  intro i
  exact (bit_lift _).mp (residue_independent_fin k (fun j => ↑(z j)) 0 hc i)

theorem unsigned_binary {k : ℕ} {x y : Fin (2^k) → ℤ} {f g : Input 2 → ℤ}
    (hx : normSum x ≤ 4) (hy : normSum y ≤ 4)
    (hf : ∀ t, reading x (halfWave k t) = 2 * halfSize k * f t)
    (hg : ∀ t, reading y (halfWave k t) = 2 * halfSize k * g t)
    (hs : ∃ t, f t = 0) (he : ∀ t, |f t|=|g t|) : f=g ∨ f= -g := by
  by_cases hn : ∃ i, x i ≠ 0
  · obtain ⟨t,ht⟩ := hs
    have hz := hf t
    rw [ht,mul_zero] at hz
    have hodd := common_from_zero hz
      (fun i => by have hh := half_odd k t i; omega) (half_apart k t) hx hn
    have hc (t) : reading (x+y) (halfWave k t) = 2*halfSize k*(f t+g t) := by
      rw [read_add,hf,hg]
      ring
    have hp := even_coefficients (x+y) (fun t => f t + g t) hc
      (fun t => by rcases abs_eq_abs.mp (he t) with h | h <;> omega)
    exact recover_common (halfSize_pos k) (half_bound k) (half_odd k)
      hx hy hf hg he hp hodd
  · push Not at hn
    left
    funext t
    have hz : f t = 0 := by
      have h := hf t
      have hh := halfSize_pos k
      simpa [reading,hn,hh.ne'] using h.symm
    have hg0 : g t = 0 := by simpa [hz] using (he t).symm
    exact hz.trans hg0.symm

end TraversalArithmetic
