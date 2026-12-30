import TraversalArithmetic.Minor

namespace TraversalArithmetic

open Finset Matrix

variable {I G : Type*} [DecidableEq I] [AddCommGroup G] [DecidableEq G]

def rows (s : I → G) : Matrix (Finset I × Finset I) I ℤ :=
  Matrix.of fun z i =>
    if (∑ j ∈ z.1, s j) = ∑ j ∈ z.2, s j ∧ (z.1.card : Bit) = (z.2.card : Bit) then
      ((if i ∈ z.1 then 1 else 0) - (if i ∈ z.2 then 1 else 0)) else 0

theorem row_entry (s : I → G) (z : Finset I × Finset I) (i : I) :
    rows s z i = -1 ∨ rows s z i = 0 ∨ rows s z i = 1 := by
  simp only [rows,Matrix.of_apply]
  split_ifs <;> simp

variable [Fintype I]

theorem rows_mul (s : I → G) (u : I → ℤ) (A B : Finset I) :
    (rows s *ᵥ u) (A,B) =
      if (∑ i ∈ A,s i) = ∑ i ∈ B,s i ∧ (A.card : Bit) = (B.card : Bit) then (∑ i ∈ A,u i) - ∑ i ∈ B,u i else 0 := by
  simp only [mulVec,dotProduct,rows,Matrix.of_apply,ite_mul,zero_mul,sub_mul,
    one_mul,sum_ite_irrel,sum_sub_distrib,full_sum,sum_const_zero]

theorem no_lift [Nonempty I] {s : I → G} {e : Bit} (hs : Apart s)
    (h : Repeated s e) (u : I → ℤ) (hu : rows s *ᵥ u = 0) :
    ∃ i, u i = 0 := by
  by_contra! hne
  obtain ⟨A,ha,unique⟩ := unique_even_or_odd hne hs e
  obtain ⟨B,hb,hpar,eq⟩ := h A ha
  have hz : (rows s *ᵥ u) (B,A) = 0 := by rw [hu]; rfl
  rw [rows_mul,ite_eq_left (And.intro eq (hpar.trans ha.symm)),sub_eq_zero] at hz
  exact hb (unique B hz eq)

variable {n : ℕ} [Fact (1 < n)]

theorem root_relation (s : I → ZMod n) (j : Finset I × Finset I) :
    (((rows s *ᵥ (fun i => (s i).val : I → ℤ)) j : ℤ) : ZMod n) = 0 := by
  obtain ⟨A,B⟩ := j
  rw [rows_mul]
  split
  · rename_i he
    simp only [Int.cast_sub,Int.cast_sum,Int.cast_natCast,ZMod.natCast_zmod_val,he.1,sub_self]
  · simp

theorem annihilator (s : I → ZMod n) (U : Matrix I (Finset I × Finset I) ℤ) (i : I) :
    ((U *ᵥ (rows s *ᵥ (fun i => (s i).val : I → ℤ))) i : ZMod n) = 0 := by
  conv_lhs => enter [1]; rw [mulVec,dotProduct]
  rw [Int.cast_sum]
  apply sum_eq_zero
  intro j _
  rw [Int.cast_mul,root_relation,mul_zero]

theorem modulus_divides [Nonempty I] {e : Bit} {s : I → ZMod n}
    (hs : Apart s) (ha : ∀ i, IsUnit (s i)) (hr : Repeated s e)
    {d : ℤ} {U : Matrix I (Finset I × Finset I) ℤ}
    (h : rows s * U * rows s = d • rows s) : (n : ℤ) ∣ d := by
  let x : I → ℤ := fun i => (s i).val
  let u := d • x - U *ᵥ (rows s *ᵥ x)
  have hv : rows s *ᵥ u = 0 := by
    dsimp only [u]
    rw [mulVec_sub,mulVec_smul,mulVec_mulVec,mulVec_mulVec,h,smul_mulVec,sub_self]
  obtain ⟨i,hi⟩ := no_lift hs hr u hv
  have hc := congrArg (Int.cast (R:=ZMod n)) hi
  change ((d * x i - (U *ᵥ (rows s *ᵥ x)) i : ℤ) : ZMod n) = ↑(0 : ℤ) at hc
  unfold x at hc
  rw [Int.cast_zero,Int.cast_sub,annihilator,sub_zero,Int.cast_mul,Int.cast_natCast,
    ZMod.natCast_zmod_val] at hc
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd d n).mp ((ha i).mul_left_eq_zero.mp hc)

theorem signal_minor (hn : n % 2 = 1) (a : I → (ZMod n)ˣ)
    (ha : Apart (fun i => (a i : ZMod n))) (hI : 1 < Fintype.card I)
    (e : Bit) (he : ∀ y : ZMod n, y ≠ 0 → ∑ i, Digit ((a i : ZMod n)*y) = e) :
    ∃ k ≤ Fintype.card I, ∃ u : Fin k → Finset I × Finset I, ∃ v : Fin k → I,
      ((rows (inverseLabel a)).submatrix u v).det ≠ 0 ∧
      (n : ℤ) ∣ ((rows (inverseLabel a)).submatrix u v).det := by
  have : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨k, hk, ⟨u,v,hd⟩, htop⟩ := choose_minor (rows (inverseLabel a))
  obtain ⟨U,hU⟩ := minor_operator (rows (inverseLabel a)) u v hd htop
  exact ⟨k,hk,u,v,hd,modulus_divides (inverse_apart a ha)
    (fun i => ((a i)⁻¹).isUnit) (repeated_units hn a hI e he) hU⟩

end TraversalArithmetic
