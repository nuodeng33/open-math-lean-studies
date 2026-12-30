import TraversalArithmetic.Bounds

namespace TraversalArithmetic

open Finset Matrix

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem rows_even (s : I → G) (z : Finset I × Finset I) :
    ((∑ i, rows s z i : ℤ) : Bit) = 0 := by
  obtain ⟨A,B⟩ := z
  have h := rows_mul s (fun _ => 1) A B
  simp only [mulVec,dotProduct,mul_one] at h
  rw [h]
  split
  · rename_i hp
    simp [hp.2]
  · simp

omit [Fintype I] in
theorem short_minor (s : I → G) {k : ℕ} (u : Fin k → Finset I × Finset I) (v : Fin k → I) :
    Short ((rows s).submatrix u v) := fun i j => row_entry s (u i) (v j)

theorem even_minor (s : I → G) {k : ℕ} (u : Fin k → Finset I × Finset I) (v : Fin k → I)
    (hd : ((rows s).submatrix u v).det ≠ 0) (hk : k = Fintype.card I) :
    EvenRows ((rows s).submatrix u v) := by
  have hv : Function.Injective v := by
    intro i j hij
    by_contra hne
    apply hd
    exact Matrix.det_zero_of_column_eq hne (fun z => by simp [hij])
  let e := Equiv.ofBijective v ((Fintype.bijective_iff_injective_and_card v).mpr
    ⟨hv,by simpa using hk⟩)
  intro i
  rw [Fintype.sum_equiv e (fun j => (rows s).submatrix u v i j) (fun j => rows s (u i) j) (fun _ => rfl)]
  exact rows_even _ _

variable {n : ℕ} [Fact (1 < n)]

omit [DecidableEq I] in
theorem odd_sparse (hn : n % 2 = 1) (a : I → (ZMod n)ˣ)
    (ha : Apart (fun i => (a i : ZMod n))) (hI : 1 < Fintype.card I)
    (e : Bit) (he : ∀ y : ZMod n, y ≠ 0 → ∑ i, Digit ((a i : ZMod n)*y) = e) :
    n^2 ≤ Fintype.card I ^ Fintype.card I := by
  classical
  obtain ⟨k,hk,u,v,hd,hv⟩ := signal_minor hn a ha hI e he
  exact (general_bound (short_minor _ u v) hd hv).trans
    ((Nat.pow_le_pow_left hk _).trans (Nat.pow_le_pow_right (by omega) hk))

omit [DecidableEq I] in
theorem odd_eight (hn : n % 2 = 1) (a : I → (ZMod n)ˣ)
    (ha : Apart (fun i => (a i : ZMod n))) (hI : 1 < Fintype.card I)
    (hm : Fintype.card I ≤ 8)
    (e : Bit) (he : ∀ y : ZMod n, y ≠ 0 → ∑ i, Digit ((a i : ZMod n)*y) = e) :
    n ≤ 864 := by
  classical
  obtain ⟨k,hk,u,v,hd,hv⟩ := signal_minor hn a ha hI e he
  apply eight_bound (short_minor _ u v) (hk.trans hm) _ hd hn hv
  intro h
  exact even_minor _ u v hd (by omega)

end TraversalArithmetic
