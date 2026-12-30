import CircuitObserve

/-! The two testing regimes compared over the integers, for every composite n too. -/

namespace CircuitLabels

variable {I V : Type*} [Fintype I] [LinearOrder I] [AddCommGroup V]
    {f : Row I → V} {n p : ℕ} {g x : V} {a b : Coeff I} {r : I}

def Off (f : Row I → V) (n : ℕ) :=
  ∀ p : ℕ, p.Prime → ¬p ∣ n → Separated f p

def FreeLabels (f : Row I → V) (n : ℕ) :=
  ∀ p : ℕ, p.Prime → p ∣ n → ∀ S q, Available f p S q

theorem good_of_off (hs : Off f n) : Good f n :=
  fun _ hp hn _ _ ha he => separate (hs _ hp hn) hp ha he

theorem free_prime (hs : Off f n) (hl : FreeLabels f n) (hp : p.Prime)
    (ha : Supported a) (he : combine f a = (p : ℤ) • x) : ∀ m, (p : ℤ) ∣ a m := by
  by_cases hn : p ∣ n
  · have zero : (fun m => (a m : ZMod p)) = (0 : Row I → ZMod p) := by
      apply independent (supported_mod ha p)
      intro S q
      obtain ⟨test,ht⟩ := hl _ hp hn S q
      rw [←read_table ha test ht,he,multiple_zero]
    exact fun m => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun zero m)
  · exact good_of_off hs _ hp hn _ _ ha he

variable [Module.IsTorsionFree ℤ V]

theorem free_cancel (hs : Off f n) (hl : FreeLabels f n) (hp : p.Prime)
    (he : Ordinary f ((p : ℤ) • x)) : Ordinary f x := by
  obtain ⟨a,ha,h⟩ := he
  have hc := free_prime hs hl hp ha h
  choose c heq using hc
  have hn : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hd : Supported c := fun m hm => ha m (by rw [heq];exact mul_ne_zero hn hm)
  rw [funext heq,multiple] at h
  exact ⟨c,hd,(smul_right_inj hn).mp h⟩

theorem free_saturated (hs : Off f n) (hl : FreeLabels f n)
    (hx : Saturation f x) : Ordinary f x := by
  obtain ⟨d,hd,ho⟩ := hx
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases e : d = 1
    · simpa [e] using ho
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd e
    obtain ⟨u,hu⟩ := hpd
    rw [hu,Nat.cast_mul,mul_smul] at ho
    have eq := free_cancel hs hl hp ho
    have hp0 : 0 < u := by rw [hu] at hd; exact Nat.pos_of_mul_pos_left hd
    have lt : u < d := by rw [hu]; exact lt_mul_of_one_lt_left hp0 hp.one_lt
    exact ih u lt hp0 eq

theorem comparison {f₀ : Row I → V} (hn : 1 < n)
    (hs₀ : Off f₀ n) (free : FreeLabels f₀ n)
    (hs : Off f n) (hc : ∀ p : ℕ, p.Prime → p ∣ n → Marked f p g)
    (hl : Lift f n g r b)
    (P₀ P : AddSubgroup V)
    (base₀ : ∀ m, Valid m → f₀ m ∈ P₀)
    (base : ∀ m, Valid m → f m ∈ P)
    (cycle : ∃ z ∈ P, Ordinary f (g-z)) :
    (∀ x, Saturation f₀ x → x ∈ P₀ ∧ Ordinary f₀ x) ∧
    (∀ x, Saturation f x → x ∈ P) ∧
    (∀ x, Saturation f x → ∃ z : ℤ, Ordinary f (x-z • g)) ∧
    (∀ z : ℤ, Ordinary f (z • g) ↔ (n : ℤ) ∣ z) ∧ Saturation f g ∧ ¬Ordinary f g := by
  refine ⟨?_,full_result hn hl (good_of_off hs) (from_atoms hc) P base cycle⟩
  intro x hx
  have he := free_saturated hs₀ free hx
  exact ⟨ordinary_mem base₀ he,he⟩

end CircuitLabels
