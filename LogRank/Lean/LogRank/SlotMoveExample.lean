module

public import LogRank.SlotMovePair

/-! An explicit family separates communication from a whole-table product bound. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SlotMove

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real PairBlock StatePick
variable {s t ρ : ℝ}

open SlotTable PairLaw
variable {D : Type} [Fintype D] [Nonempty D] [Fintype I] [Fintype J]

theorem excludes {H : D → D → Bool} (hw : Walsh (Paths.signed H))
    (hm : 8*(k+1) ≤ m) (hd : (2*k)^2 < Fintype.card D) :
    ¬ ProductRate.Cheap (table m H) k := by
  rintro ⟨I,J,_,_,P,Q,hp,hq,hr,hs,hl⟩
  have h := bound (t := k) hw (by omega) hp hq hr hs hl (Nat.cast_nonneg _)
  have h₁ : (2:ℝ)*k < √(Fintype.card D:ℝ) := by
    rw [← sq_lt_sq₀ (by positivity) (by positivity),Real.sq_sqrt (by positivity)]
    exact_mod_cast hd
  have h₂ : 1/2 ≤ 1-4*(1+(k:ℝ))/m := by
    have h₀ : 0 < (m:ℝ) := Nat.cast_pos.mpr (by omega)
    have h₃ : (8:ℝ)*(k+1) ≤ m := by exact_mod_cast hm
    rw [le_sub_comm,div_le_iff₀ h₀]
    linarith
  linarith only [h₁,h,(mul_le_mul_of_nonneg_left h₂ (Real.sqrt_nonneg (Fintype.card D:ℝ)))]

def exampleTable (n : ℕ) := table (2^(4+n)) (parity (2*(n+2)))

theorem elementary (n : ℕ) :
    (commMatrix (exampleTable n)).rank ≤ 2^(4*n+12) ∧
    detCommComplexity (exampleTable n) ≤ 4*n+16 ∧
    ∀ k ≤ 2^n, ¬ ProductRate.Cheap (exampleTable n) k := by
  have h (d : ℕ) : Fintype.card (Paths.Bits d) = 2^d := by
    simp [Paths.Bits,Paths.Word]
  refine ⟨(SlotTable.rank_le _ _).trans ?_,(SlotTable.comm_le _ _).trans ?_,?_⟩
  · rw [h,← pow_add,← pow_add]
    exact le_of_eq (congrArg (fun u : ℕ => 2^u) (by omega))
  · rw [h]
    simp only [height,Nat.log_pow (by decide : 1 < 2)]
    omega
  intro k hk
  refine excludes (m := 2^(4+n)) (H := parity (2*(n+2))) (fun i j => ?_) ?_ ?_
  · rw [SlotTable.parity_orthogonal]
    by_cases he : i = j <;> simp [he]
  · rw [pow_add]
    have : 0 < 2^n := by positivity
    norm_num
    omega
  rw [h,mul_comm 2 (n+2),pow_mul,pow_add]
  exact Nat.pow_lt_pow_left (by
    have : 0 < 2^n := by positivity
    norm_num
    omega) (by decide)

end LogRank.SlotMove
