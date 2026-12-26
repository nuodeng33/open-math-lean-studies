module

public import TensorFrontiers.TR19.Effective.Cost
public import TensorFrontiers.TR19.Formula

/-! Input expression budgets for both the minimax and the separation problems. -/

@[expose] public section
set_option autoImplicit false
open TensorFrontiers.Exact Polynomial
open scoped Polynomial

namespace TensorFrontiers.TR19.Effective

variable {ι : Type} {k l : ℕ}

theorem singleton {p : ZPoly ι} (hk : 1 ≤ k) (h : Cost k p) : Family k {p} :=
  ⟨by simpa using hk, by simpa using h⟩

theorem join {A B : Finset (ZPoly ι)} (ha : Family k A) (hb : Family l B) :
    Family (k+l) (Isolation.merge A B) := by
  classical
  unfold Isolation.merge
  refine ⟨(Finset.card_union_le _ _).trans (Nat.add_le_add ha.1 hb.1),?_⟩
  intro p hp
  rcases Finset.mem_union.mp hp with h | h
  · exact (ha.2 p h).mono (Nat.le_add_right ..)
  exact (hb.2 p h).mono (Nat.le_add_left ..)

theorem Cost.powerX (i : ι) (j : ℕ) :
    Cost (j+1) ((MvPolynomial.X i : ZPoly ι)^j) := by
  induction j with
  | zero => simpa using (Cost.one (ι := ι) (by decide : 1 ≤ 1))
  | succ j ih =>
    rw [pow_succ]
    exact ih.mul (.variableX _)

theorem slot_bound {p : ℤ[X]} (h : Box k p) (j : Bool) :
    Cost (2*k+3) (Isolation.Gap.slot p j) := by
  rw [Isolation.Gap.slot, Polynomial.eval₂_eq_sum_range]
  have hb := h.1
  refine (Cost.sum (k := k+2) ?_).mono (by rw [Finset.card_range]; omega)
  intro r hr
  have hr' := Finset.mem_range.mp hr
  change Cost (k+2) ((p.coeff r : ZPoly Isolation.Gap.Label) * MvPolynomial.X (some j) ^ r)
  exact (Cost.scalar _ ((h.2 r).trans (by omega))).mul
    ((Cost.powerX _ _).mono (by omega))

theorem slot_pair {p q : ℤ[X]} (hp : Box k p) (hq : Box k q) (j : Bool) :
    Cost (2*k+4) (Isolation.Gap.slot (p * q) j) := by
  rw [Isolation.Gap.slot, Polynomial.eval₂_mul]
  exact (slot_bound hp j).mul (slot_bound hq j)

theorem difference_input {p q : ℤ[X]} (hp : Box k p) (hq : Box k q) :
    Family (4*k+11) (Isolation.Gap.equations (p*q)).guards := by
  rw [Isolation.Gap.equations, Isolation.both_guards, Isolation.both_guards]
  have h : Cost 3 Isolation.Gap.inverse :=
    ((Cost.variableX _).mul ((Cost.variableX _).sub (Cost.variableX _))).sub
      (Cost.one (by decide))
  have hs := join (join (singleton (by omega) (slot_pair hp hq false))
    (singleton (by omega) (slot_pair hp hq true))) (singleton (by decide) h)
  exact hs.mono (by omega)

variable {d : ℕ} (n : Fin d → ℕ)

def startSize : ℕ := (∏ i, n i) + (∑ i, n i) + d + 6

theorem index_count : Fintype.card (Index n) = ∏ i, n i := by
  simp [Index, Fintype.card_pi]

theorem entry_count : Fintype.card (Entry n) = ∑ i, n i := by
  simp [Entry]

theorem sphere_input : Family (startSize n) {sphere n} := by
  refine singleton (by unfold startSize; omega) ?_
  have hp : Cost (2 + (Finset.univ : Finset (Index n)).card) (∑ i : Index n,
      (MvPolynomial.X (TR19.coeff n i) : ZPoly (Slot n)) ^ 2) := by
    refine Cost.sum ?_
    intro i _
    rw [pow_two]
    exact (Cost.variableX _).mul (.variableX _)
  refine (hp.sub (Cost.one (by omega))).mono ?_
  rw [Finset.card_univ, index_count]
  unfold startSize
  omega

theorem factor_input : Family (startSize n) (Isolation.collect (factor n)) := by
  classical
  have hs : Isolation.collect (factor n) = Finset.univ.image (factor n) := by
    ext p
    simp [Isolation.collect, eq_comm]
  rw [hs]
  refine ⟨Finset.card_image_le.trans (by simp [startSize]; omega),?_⟩
  intro p hp
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
  unfold factor
  refine ((Cost.sum (k := 2) ?_).sub (Cost.one (by omega))).mono ?_
  · intro j _
    rw [pow_two]
    exact (Cost.variableX _).mul (.variableX _)
  have ht : n i ≤ ∑ j, n j := Finset.single_le_sum (fun j _ => Nat.zero_le (n j))
    (Finset.mem_univ i)
  rw [Finset.card_univ,Fintype.card_fin]
  unfold startSize
  omega

theorem tensor_input : Family (startSize n) {testForm n} := by
  refine singleton (by unfold startSize; omega) ?_
  have ht (a : Index n) : Cost (1+d+1)
      (MvPolynomial.X (TR19.coeff n a) * ∏ i, MvPolynomial.X (coord n ⟨i,a i⟩) :
        ZPoly (Slot n)) := by
    apply (Cost.variableX _).mul
    simpa using Cost.prod (S := Finset.univ) (k := 1)
      (f := fun i : Fin d => (MvPolynomial.X (coord n ⟨i,a i⟩) : ZPoly (Slot n)))
      le_rfl (fun _ _ => .variableX _)
  have hv := Cost.sum (S := Finset.univ) (fun a _ => ht a)
  rw [testForm,pow_two]
  refine ((hv.mul hv).sub (Cost.variableX _)).mono ?_
  rw [Finset.card_univ,index_count]
  unfold startSize
  omega

theorem inputs : Family (startSize n + startSize n) (checks n).guards := by
  rw [checks, Isolation.implies_guards, Isolation.each_guards]
  exact join (factor_input n) (tensor_input n)

end TensorFrontiers.TR19.Effective
