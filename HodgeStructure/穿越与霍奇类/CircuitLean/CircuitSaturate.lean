import CircuitPrime

/-! Finite descent on a positive denominator. The good-prime tests and
the centered bad-prime tables suffice for global integral generation. -/

namespace CircuitLabels

variable {I V : Type*} [Fintype I] [LinearOrder I] [AddCommGroup V]
    {f : Row I → V} {n : ℕ} {g x : V} {r : I} {b : Coeff I}

def Expanded (f : Row I → V) (g : V) (r : I) (x : V) : Prop :=
  ∃ (a : Coeff I) (z : ℤ), Supported a ∧ a (pair r r) = 0 ∧ combine f a + z • g = x

variable [Module.IsTorsionFree ℤ V]

theorem remove_prime (hl : Lift f n g r b) (hg : Good f n) (hj : Coupled f n g)
    {p : ℕ} (hp : p.Prime) (h : Expanded f g r ((p : ℤ) • x)) :
    Expanded f g r x := by
  obtain ⟨a,z,ha,hd,he⟩ := h
  obtain ⟨⟨v,hv⟩,hv'⟩ := prime_case hl hg hj hp ha hd he
  obtain ⟨c,hc,hz,eq⟩ := divide_coeff hp ha hd hv'
  have hn : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [hv,eq,multiple,mul_smul,←smul_add] at he
  exact ⟨c,v,hc,hz,(smul_right_inj hn).mp he⟩

theorem saturates (hl : Lift f n g r b) (hg : Good f n) (hj : Coupled f n g)
    (h : Saturation f x) : Expanded f g r x := by
  obtain ⟨d,hd,ho⟩ := h
  have he : Expanded f g r ((d : ℤ) • x) := normalize hl ho
  clear ho
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases e : d = 1
    · simpa [e] using he
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd e
    obtain ⟨u,hu⟩ := hpd
    rw [hu,Nat.cast_mul,mul_smul] at he
    have eq := remove_prime hl hg hj hp he
    have hp0 : 0 < u := by
      rw [hu] at hd
      exact Nat.pos_of_mul_pos_left hd
    have lt : u < d := by rw [hu]; exact lt_mul_of_one_lt_left hp0 hp.one_lt
    exact ih u lt hp0 eq

omit [Module.IsTorsionFree ℤ V] in
theorem ordinary_mem {P : AddSubgroup V} (h : ∀ m, Valid m → f m ∈ P)
    (hx : Ordinary f x) : x ∈ P := by
  obtain ⟨a,ha,rfl⟩ := hx
  apply sum_mem
  intro m _
  by_cases hz : a m = 0
  · simp [hz]
  · exact P.zsmul_mem (h m (ha _ hz)) _

theorem actual (hl : Lift f n g r b) (hg : Good f n) (hj : Coupled f n g)
    (P : AddSubgroup V) (base : ∀ m, Valid m → f m ∈ P)
    (cycle : ∃ z ∈ P, Ordinary f (g-z)) (h : Saturation f x) : x ∈ P := by
  obtain ⟨y,hy,hd⟩ := cycle
  have gt : g ∈ P := by simpa using add_mem (ordinary_mem base hd) hy
  obtain ⟨a,w,ha,_,rfl⟩ := saturates hl hg hj h
  exact add_mem (ordinary_mem base ⟨a,ha,rfl⟩) (P.zsmul_mem gt w)

end CircuitLabels
