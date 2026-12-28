module

public import WitnessSampling.Survival

@[expose] public section
namespace MultiplicationBudget.WitnessSampling
open WitnessRows Finset
noncomputable section

open scoped BigOperators Pointwise
variable {A D : Finset ℤ} {h R : ℕ} {w : Quad} {i j k : Fin h}

def pool (h : ℕ) (A D : Finset ℤ) (R : ℕ) :=
  (univ : Finset (Fin h)).offDiag ×ˢ witnesses A D R

def kept (A : Finset ℤ) (R : ℕ) (f : Draw h D) :=
  (pool h A D R).filter fun s => survives A R s.1 s.2 f

lemma pool_mem {p : Index h} :
    p ∈ pool h A D R ↔ p.1.1 ≠ p.1.2 ∧ p.2 ∈ witnesses A D R := by
  simp [pool,mem_offDiag]

lemma kept_sum (A : Finset ℤ) (R : ℕ) (f : Draw h D) :
    ((kept A R f).card:ℝ) = ∑ p ∈ pool h A D R, reward A R p.1 p.2 f := by
  unfold reward kept
  rw [sum_boole]

lemma enough (large : 3 ≤ h) (many : 12*D.card^2 ≤ (witnesses A D R).card) :
    6*h^2*(4*D.card^2) ≤ (pool h A D R).card*3 := by
  let B := (univ : Finset (Fin h)).offDiag
  have bound : 6*h^2 ≤ B.card*9 := by
    unfold B
    rw [offDiag_card,card_univ,Fintype.card_fin]
    have le : 3*h ≤ h*h := Nat.mul_le_mul_right _ large
    rw [sq]
    omega
  rw [pool,card_product]
  change _ ≤ B.card * _ * _
  linarith only [Nat.mul_le_mul_right (4*D.card^2) bound,Nat.mul_le_mul_left B.card many]

theorem sample [Nonempty D] (large : 3 ≤ h) (small : 16*h^2*R ≤ D.card)
    (many : 12*D.card^2 ≤ (witnesses A D R).card) :
    ∃ f : Draw h D, 6*h^2 ≤ (kept A R f).card := by
  have good := card_pos.mpr (Finset.nonempty_coe_sort.mp (inferInstance : Nonempty D))
  have le : (6:ℝ)*h^2 ≤ 𝔼 f : Draw h D, ((kept A R f).card:ℝ) := by
    simp_rw [kept_sum]
    rw [expect_sum_comm]
    apply le_trans _ (sum_le_sum (s := pool h A D R) fun _ hp =>
      probability (pool_mem.mp hp).1 (pool_mem.mp hp).2 small)
    rw [sum_const,nsmul_eq_mul,←mul_div_assoc,le_div_iff₀ (by positivity)]
    exact_mod_cast enough large many
  obtain ⟨f,_,ok⟩ := exists_le_of_le_expect univ_nonempty le
  exact ⟨f,by exact_mod_cast ok⟩

end
end MultiplicationBudget.WitnessSampling
