import CircuitLattice

/-! Both prime cases imply divisibility in the replacement basis. -/

namespace CircuitLabels

variable {I V : Type*} [Fintype I] [LinearOrder I] [AddCommGroup V]
    {f : Row I → V} {n p : ℕ} {g x : V} {r : I} {a b : Coeff I} {z : ℤ}

theorem away_divides (hl : Lift f n g r b) (hg : Good f n)
    (hp : p.Prime) (hn : ¬p ∣ n) (ha : Supported a) (hd : a (pair r r) = 0)
    (he : combine f a + z • g = (p : ℤ) • x) :
    (p : ℤ) ∣ z ∧ ∀ m, (p : ℤ) ∣ a m := by
  have hc : combine f (fun m => (n : ℤ)*a m + z*b m) =
      (p : ℤ) • (n : ℤ) • x := by
    rw [linear,hl.2.2,smul_comm z,←smul_add,he,smul_comm]
  have hz := hg p hp hn _ _ (supported_linear ha hl.1 _ _) hc
  have hzp : (p : ℤ) ∣ z := by simpa [hd,hl.2.1] using hz (pair r r)
  refine ⟨hzp,fun m => ?_⟩
  have hh := (dvd_add_left (dvd_mul_of_dvd_left hzp (b m))).mp (hz m)
  rw [←Int.natAbs_dvd_natAbs,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast] at hh
  rw [←Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
  exact (hp.dvd_mul.mp hh).resolve_left hn

theorem joint_divides (hj : Coupled f n g)
    (hp : p.Prime) (hn : p ∣ n) (ha : Supported a) (hd : a (pair r r) = 0)
    (he : combine f a + z • g = (p : ℤ) • x) :
    (p : ℤ) ∣ z ∧ ∀ m, (p : ℤ) ∣ a m := by
  obtain ⟨extra,test⟩ := hj p hp hn
  obtain ⟨trace,lookup⟩ := test a z x ha he
  have h := replace_one (supported_mod ha p) r (by simp [hd]) trace extra lookup
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd z p).mp h.1,
    fun m => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun h.2 m)⟩

theorem prime_case (hl : Lift f n g r b) (hg : Good f n) (hj : Coupled f n g)
    (hp : p.Prime) (ha : Supported a) (hd : a (pair r r) = 0)
    (he : combine f a + z • g = (p : ℤ) • x) :
    (p : ℤ) ∣ z ∧ ∀ m, (p : ℤ) ∣ a m := by
  by_cases hn : p ∣ n
  · exact joint_divides hj hp hn ha hd he
  · exact away_divides hl hg hp hn ha hd he

omit [Fintype I] in
theorem divide_coeff (hp : p.Prime) (ha : Supported a) (hd : a (pair r r) = 0)
    (hv : ∀ m, (p : ℤ) ∣ a m) :
    ∃ c : Coeff I, Supported c ∧ c (pair r r) = 0 ∧ a = fun m => (p : ℤ)*c m := by
  choose c hc using hv
  have hn : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  refine ⟨c,fun m hm => ha _ (by rw [hc];exact mul_ne_zero hn hm),?_,funext hc⟩
  exact (mul_eq_zero.mp ((hc _).symm.trans hd)).resolve_left hn

end CircuitLabels
