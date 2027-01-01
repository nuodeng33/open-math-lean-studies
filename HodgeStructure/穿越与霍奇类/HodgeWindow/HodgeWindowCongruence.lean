import HodgeWindowMatrix

namespace HodgeWindow

variable {I : Type*} {T : Motion I}

theorem app_add (S T : Motion I) (x : Grid I) : (S+T) x = S x + T x := rfl

theorem total_mod (h : third T) (m : ℕ) (x : Grid I) :
    ∃ y : Grid I, tally T m x = m • x + (3 : ℕ) • y := by
  induction m with
  | zero => exact ⟨0, by simp [tally]⟩
  | succ m ih =>
    obtain ⟨y,hy⟩ := ih
    obtain ⟨z,hz⟩ := raised h m x
    refine ⟨y+z, ?_⟩
    rw [tally, app_add, hy, hz, smul_add, succ_nsmul x m, add_add_add_comm]

theorem third_total (h : third T) {x : Grid I} (hz : tally T 3 x = 0) :
    ∃ y : Grid I, x = (3 : ℕ) • y := by
  obtain ⟨y,hy⟩ := h x
  obtain ⟨z,he⟩ := h y
  have eq : x + T x + T (T x) = 0 := by
    simpa only [tally, app_add, pow_zero, pow_one, pow_two, app_mul,
       show (0 : Motion I) x = 0 from rfl, zero_add, show (1 : Motion I) x = x from rfl] using hz
  have hh : T (T x) = (x + (3:ℕ) • y) + (3:ℕ) • (y + (3:ℕ) • z) := by
    rw [hy, map_add, map_nsmul, hy, he]
  rw [hh, hy] at eq
  refine ⟨-(y+z), ?_⟩
  ext i
  have hi := congrFun eq i
  simp only [Pi.add_apply, Pi.zero_apply, Pi.neg_apply, Pi.smul_apply] at hi ⊢
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at hi ⊢
  omega

end HodgeWindow
