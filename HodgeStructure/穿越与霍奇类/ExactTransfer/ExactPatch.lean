import ExactProbe

namespace Transit.Exact

variable {V : Type*} [AddCommGroup V]
variable {Q : Form ℤ V} {x e f u v w y t : V} {m n k : ℤ}

/-- Moving the argument by a multiple of the modulus keeps a coprime reading. -/
theorem safe_add (h : IsCoprime m (evalAt Q x e f t)) (w : V) :
    IsCoprime m (evalAt Q x e f (t + m • w)) := by
  obtain ⟨a,b,hb⟩ := h
  refine ⟨a-b*(Q.b x w - (Q.b t w + m * Q.q w) * Q.b x f),b,?_⟩
  unfold evalAt at *
  rw [b_add,b_mul,pencil]
  linear_combination hb

def chart (Q : Form ℤ V) (x e f : V) (m : ℤ) : Prop :=
  ∃ t ∈ orth Q e f, IsCoprime m (evalAt Q x e f t)

theorem glue (cop : IsCoprime m n)
    (g : chart Q x e f m) (h : chart Q x e f n) : chart Q x e f (m*n) := by
  obtain ⟨a,ha,A⟩ := g
  obtain ⟨b,hb,B⟩ := h
  obtain ⟨z,hz,r,s,hr,hs⟩ := two_congruences cop ha hb
  refine ⟨z,hz,IsCoprime.mul_left ?_ ?_⟩
  · rw [hr]
    exact safe_add A _
  · rw [hs]
    exact safe_add B _

/-- No separate choice of affine chart for different primes. -/
theorem one_chart {d : ℕ} (hd : d ≠ 0) (g : Frame Q e f u v)
    (hy : IsCoprime (d:ℤ) (Q.b x y)) : chart Q x e f d := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases hh : d=1
    · subst d
      exact ⟨0,(orth Q e f).zero_mem,by rw [Nat.cast_one]; exact isCoprime_one_left⟩
    obtain ⟨p,hp,l,hl⟩ := Nat.exists_prime_and_dvd hh
    have h0 : l ≠ 0 := by intro hz; rw [hl,hz,mul_zero] at hd; exact hd rfl
    have ht : l < d := by
      rw [hl]
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt (Nat.pos_of_ne_zero h0)
    rw [hl,Nat.cast_mul] at hy ⊢
    have h1 := ih l ht h0 (hy.of_isCoprime_of_dvd_left (dvd_mul_left (l:ℤ) (p:ℤ)))
    by_cases hv : p ∣ l
    · obtain ⟨t,ht,hb⟩ := h1
      exact ⟨t,ht,(hb.of_isCoprime_of_dvd_left
        (show (p:ℤ) ∣ (l:ℤ) by exact_mod_cast hv)).mul_left hb⟩
    have h2 := prime_chart hp g (hy.of_isCoprime_of_dvd_left (dvd_mul_right (p:ℤ) (l:ℤ)))
    exact glue (Nat.isCoprime_iff_coprime.mpr (hp.coprime_iff_not_dvd.mpr hv)) h2 h1

end Transit.Exact
