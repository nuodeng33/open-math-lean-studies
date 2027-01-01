import FaceSelectEval

/-! Total slack degree, measured without an exponential dependence on row count. -/

namespace FaceSelect

variable {I J D R K : Type*} [Fintype J]
  [AddCommMonoid D] [Monoid R] [Field K]

def Costs (G : Grading D R) (u : D →+ (J → ℤ)) : Prop :=
  ∀ d, (∀ j, 0 ≤ u d j) ∧ (∑ j, u d j) ≤ (G.cost d : ℤ)

theorem weight_upper {G : Grading D R} {A : I → J → ℤ}
    {u : D →+ (J → ℤ)} {B : ℕ}
    (ha : ∀ i j, A i j ≤ (B : ℤ)) (hu : Costs G u) (d : D) (i : I) :
    weight A u i d ≤ (B : ℤ) * (G.cost d : ℤ) := by
  calc
    weight A u i d ≤ ∑ j, (B : ℤ) * u d j :=
      Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (ha i j) ((hu d).1 j))
    _ = B * (∑ j, u d j) := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (hu d).2 (Int.natCast_nonneg _)

theorem weight_zero {G : Grading D R} {A : I → J → ℤ}
    {u : D →+ (J → ℤ)} {B : ℕ}
    (ha : ∀ i j, A i j ≤ (B : ℤ)) (hu : Costs G u) :
    ∀ d, G.cost d = 0 → ∀ i, weight A u i d ≤ 0 := by
  intro d hd i
  simpa only [hd, Int.natCast_zero, mul_zero] using weight_upper ha hu d i

variable [Fintype I]

theorem total_le {G : Grading D R} {A : I → J → ℤ}
    {u : D →+ (J → ℤ)} {B N : ℕ}
    {x : R →* K} {y : I → K} {d : D} {p : R} {m : I → ℕ}
    (ha : ∀ i j, A i j ≤ (B : ℤ)) (hu : Costs G u)
    (hf : Full G x (weight A u) y d p m) (hd : G.cost d ≤ N) :
    Total G d m ≤ (1 + Fintype.card I * B) * N := by
  have hm (i : I) : m i ≤ B * G.cost d := by
    have h := weight_upper ha hu d i
    rw [hf.2.2.1 i] at h
    exact_mod_cast h
  have hs : (∑ i, m i) ≤ Fintype.card I * (B * G.cost d) := by
    simpa only [Finset.card_univ, smul_eq_mul] using
      Finset.sum_le_card_nsmul Finset.univ m _ (fun i _ => hm i)
  calc
    _ ≤ G.cost d + Fintype.card I * (B * G.cost d) := Nat.add_le_add_left hs _
    _ = (1 + Fintype.card I * B) * G.cost d := by rw [add_mul, one_mul, mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_left _ hd

end FaceSelect
