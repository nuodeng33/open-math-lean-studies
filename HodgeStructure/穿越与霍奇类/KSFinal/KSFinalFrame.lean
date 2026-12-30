import KSFinalSeparation

open CliffordAlgebra
namespace KSFinal
noncomputable section

variable {K M N : Type*} [Field K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {Q : QuadraticForm K M} {Q' : QuadraticForm K N}

variable {n : ℕ}

/-- An ordered orthogonal frame. Slot zero supplies parity, and the other
    slots encode independently testable right factors. -/
structure Frame (Q : QuadraticForm K M) (n : ℕ) where
  b : Module.Basis (Fin (n+1)) K M
  orth : ∀ {i j}, i ≠ j → Q.IsOrtho (b i) (b j)
  norm : ∀ i, Q (b i) ≠ 0

namespace Frame

theorem exists_frame [Invertible (2 : K)] [FiniteDimensional K M]
    (hq : (QuadraticMap.associated Q).SeparatingLeft)
    (hn : Module.finrank K M = n+1) : Nonempty (Frame Q n) := by
  obtain ⟨b,hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis
    (QuadraticForm.associated_isSymm K Q)
  have hq' := hb.not_isOrtho_basis_self_of_separatingLeft hq
  simp_rw [QuadraticMap.associated_eq_self_apply] at hq'
  have ho : ∀ {i j}, i ≠ j → Q.IsOrtho (b i) (b j) :=
    fun hi => QuadraticMap.associated_isOrtho.mp (hb hi)
  let e := finCongr hn
  refine ⟨⟨b.reindex e,?_,?_⟩⟩
  · intro i j hij
    simpa using ho (e.symm.injective.ne hij)
  · intro i
    simpa using hq' (e.symm i)

variable (B : Frame Q n)

def test (i : Fin n) : even Q :=
  ⟨ι Q (B.b i.succ) * ι Q (B.b 0), ι_mul_ι_mem_evenOdd_zero Q _ _⟩

def letters (l : List (Fin n)) : CliffordAlgebra Q :=
  (l.map fun i => ι Q (B.b i.succ)).prod

def tailWord (s : Finset (Fin n)) := B.letters s.toList

def frontWord (s : Finset (Fin n)) := ι Q (B.b 0) ^ s.card

theorem test_unit (i : Fin n) : IsUnit (B.test i).val :=
  (letter_unit _ (B.norm i.succ)).mul (letter_unit _ (B.norm 0))

theorem front_unit (s : Finset (Fin n)) : IsUnit (B.frontWord s) :=
  (letter_unit _ (B.norm 0)).pow _

theorem letters_nil : B.letters [] = 1 := rfl

theorem letters_cons (i : Fin n) (l : List (Fin n)) :
    B.letters (i :: l) = ι Q (B.b i.succ) * B.letters l := by
  simp only [letters, List.map_cons, List.prod_cons]

theorem letters_unit (l : List (Fin n)) : IsUnit (B.letters l) := by
  induction l with
  | nil => rw [letters_nil]; exact isUnit_one
  | cons a l ih => rw [letters_cons]; exact (letter_unit _ (B.norm a.succ)).mul ih

theorem tail_unit (s : Finset (Fin n)) : IsUnit (B.tailWord s) := B.letters_unit _

theorem test_letter (i j : Fin n) :
    (B.test i).val * ι Q (B.b j.succ) =
      if i = j then -(ι Q (B.b j.succ) * (B.test i).val)
      else ι Q (B.b j.succ) * (B.test i).val := by
  change ι Q (B.b i.succ) * ι Q (B.b 0) * _ = _
  rw [mul_assoc, ι_mul_ι_comm_of_isOrtho (B.orth (Fin.succ_ne_zero j).symm),
    mul_neg, ← mul_assoc]
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl, mul_assoc]
    rfl
  · rw [ite_eq_right hij, ι_mul_ι_comm_of_isOrtho
      (B.orth ((Fin.succ_injective _).ne hij)), neg_mul, neg_neg, mul_assoc]
    rfl

theorem test_letters (i : Fin n) (l : List (Fin n)) (hl : l.Nodup) :
    (B.test i).val * B.letters l =
      if i ∈ l then -(B.letters l * (B.test i).val) else B.letters l * (B.test i).val := by
  induction l with
  | nil => simp [letters_nil]
  | cons j l ih =>
    obtain ⟨hj,ht⟩ := List.nodup_cons.mp hl
    rw [letters_cons, ← mul_assoc, test_letter]
    by_cases h : i = j
    · subst j
      simp [mul_assoc, ih ht, hj]
    · by_cases hm : i ∈ l <;> simp [h,mul_assoc,ih ht,hm]

theorem tail_sign (i : Fin n) (s : Finset (Fin n)) :
    (B.test i).val * B.tailWord s =
      if i ∈ s then -(B.tailWord s * (B.test i).val) else B.tailWord s * (B.test i).val := by
  simpa only [Finset.mem_toList, tailWord] using B.test_letters i _ s.nodup_toList

theorem separate [Invertible (2 : K)] {a : Finset (Fin n) → CliffordAlgebra Q}
    (h : ∀ x : even Q, (∑ s, a s * x.val * B.tailWord s) = 0) :
    ∀ s, a s = 0 :=
  separate_all B.test B.test_unit B.tail_sign B.tail_unit h

end Frame
end
end KSFinal
