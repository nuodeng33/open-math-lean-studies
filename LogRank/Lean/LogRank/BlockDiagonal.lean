module

public import LogRank.BlockHoffman
public import LogRank.BlockSpectrum
public import LogRank.Width

/-! Counting the diagonal across an arbitrary covering of the zero cells. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BlockLift

open Finset
variable {n m : ℕ}


variable {f : Square n → Square n → Bool}

theorem independent_card (hn : n = 64*m) (hm : 16 ≤ m) (hf : Rich f)
    {A : Finset (Square n)} (h : ∀ x ∈ A, ∀ y ∈ A, f x y = false) :
    2^(m*m) * A.card ≤ Fintype.card (Square n) :=
  independence freq A (freq_top hn hm) (freq_lower hn hm)
    fun x hx y hy => freq_support hf (h x hx y hy)

theorem cover_card {k : ℕ} (hn : n = 64*m) (hm : 16 ≤ m)
    (hf : Rich f) (hd : ∀ x, f x x = false) (hc : Covers f false k) :
    2^(m*m) ≤ k := by
  classical
  obtain ⟨A,B,h⟩ := hc
  let U (i : Fin k) := univ.filter fun x => x ∈ A i ∧ x ∈ B i
  have hu (i : Fin k) : 2^(m*m) * (U i).card ≤ Fintype.card (Square n) := by
    apply independent_card hn hm hf
    intro x hx y hy
    exact (h x y).mpr ⟨i,(mem_filter.mp hx).2.1,(mem_filter.mp hy).2.2⟩
  have he : univ ⊆ univ.biUnion U := by
    intro x _
    obtain ⟨i,hA,hB⟩ := (h x x).mp (hd x)
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,hA,hB⟩⟩
  have hle : Fintype.card (Square n) ≤ ∑ i, (U i).card := by
    rw [← card_univ]
    exact (card_le_card he).trans card_biUnion_le
  have hb := Nat.mul_le_mul_left (2^(m*m)) hle
  rw [mul_sum] at hb
  have hb' := hb.trans (sum_le_sum fun i _ => hu i)
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hb'
  exact Nat.le_of_mul_le_mul_right hb' Fintype.card_pos

open LogRankConjecture in
theorem depth_lower (hn : n = 64*m) (hm : 16 ≤ m)
    (hf : Rich f) (hd : ∀ x, f x x = false) :
    m*m ≤ detCommComplexity f := by
  have h := cover_card hn hm hf hd ((computes_min f).covers false)
  exact (pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp h

end LogRank.BlockLift
