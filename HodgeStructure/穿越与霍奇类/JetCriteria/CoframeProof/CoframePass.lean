import CoframeStep

noncomputable section
namespace Coframe

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {b : ℕ}
variable {x y z : Fin b → V}

structure Cost (R V : Type*) [CommRing R] [AddCommGroup V] [Module R V] where
  fee : (V ≃ₗ[R] V) → ℕ
  base : fee (LinearEquiv.refl R V) = 0
  rev : ∀ U, fee U.symm = fee U
  add : ∀ U W, fee (U.trans W) ≤ fee U + fee W

theorem initial (m : Mixed R x z) (c : Cost R V) (k : ℕ)
    (step : ∀ j, c.fee (move m j) ≤ k) (n : ℕ) (hn : n ≤ b) :
    ∃ U : V ≃ₗ[R] V, c.fee U ≤ n * k ∧
      ∀ i : Fin b, U (x i) = if i.val < n then z i else x i := by
  induction n with
  | zero =>
    refine ⟨LinearEquiv.refl R V, by simp [c.base], ?_⟩
    exact fun i => by simp
  | succ n ih =>
    obtain ⟨U, h, e⟩ := ih (by omega)
    let j : Fin b := ⟨n,hn⟩
    refine ⟨U.trans (move m j), ?_, ?_⟩
    · rw [Nat.succ_mul]
      exact (c.add _ _).trans (Nat.add_le_add h (step j))
    intro i
    rw [LinearEquiv.trans_apply, e]
    have a : i.val < n ↔ i < j := Iff.rfl
    have f : i.val < n + 1 ↔ i ≤ j := Nat.lt_succ_iff
    simp only [a, f]
    exact oneStep m j i

theorem pass (m : Mixed R x z) (c : Cost R V) (k : ℕ)
    (step : ∀ j, c.fee (move m j) ≤ k) :
    ∃ U : V ≃ₗ[R] V, c.fee U ≤ b * k ∧ ∀ i, U (x i) = z i := by
  obtain ⟨U, h, f⟩ := initial m c k step b le_rfl
  exact ⟨U,h,fun i => (f i).trans (ite_eq_left i.isLt)⟩

theorem align (m : Mixed R x z) (n : Mixed R y z) (c : Cost R V) (k : ℕ)
    (first : ∀ j, c.fee (move m j) ≤ k) (second : ∀ j, c.fee (move n j) ≤ k) :
    ∃ U : V ≃ₗ[R] V, c.fee U ≤ 2 * b * k ∧ ∀ i, U (x i) = y i := by
  obtain ⟨S,h,f⟩ := pass m c k first
  obtain ⟨T,j,g⟩ := pass n c k second
  refine ⟨S.trans T.symm,?_,?_⟩
  · rw [mul_assoc, two_mul]
    apply (c.add _ _).trans
    rw [c.rev]
    exact Nat.add_le_add h j
  intro i
  rw [LinearEquiv.trans_apply, f, ← g, LinearEquiv.symm_apply_apply]

end Coframe
