module

public import RankCompetition.NR01.TransferTransition
public import RankCompetition.NR01.TransferMirror

/-! The exact symmetric nonnegative trifactorization rank of the
squared chord distances of a regular polygon, in half-distance
normalization. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical Matrix

namespace RankCompetition.NR01.Transfer
open RankCompetition.NR01.Odd Odd.Gon

theorem upper_distance (n : ℕ) (hn : 3 ≤ n) :
    SymmetricFactors (distance n) (prediction n) := by
  let k := Nat.clog 2 n
  have hk : 2 ≤ k := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by norm_num;omega)
  have hp : n ≤ 2^k := Nat.le_pow_clog (by decide) _
  let x := fun i : Fin n => i.val
  have he : distance n = lineDistance n x := by
    ext i j
    simp only [distance,lineDistance,Matrix.of_apply,ray,x,sub_mul]
  rw [he]
  have h₀ : 2^(k-1) = 2^(k-2)*2 := by
    rw [← pow_succ, show k-2+1=k-1 by omega]
  change SymmetricFactors _ (if n ≤ 2^(k-1)+2^(k-2) then 2*k-1 else 2*k)
  split
  next h =>
    rw [show 2*k-1 = 3+2*(k-2) by omega]
    exact line_upper (m := 3) (by omega) (k-2) x (fun i =>
      ⟨i.isLt.trans_le (by omega),i.isLt⟩)
  next =>
    have h : 2^k = 2^(k-1)*2 := by
      rw [← pow_succ,show k-1+1=k by omega]
    rw [show 2*k = 2+2*(k-1) by omega]
    exact line_upper (m := 2) (by omega) (k-1) x (fun i =>
      ⟨i.isLt.trans_le (by omega),i.isLt⟩)

theorem exact_distance (n : ℕ) (hn : 3 ≤ n) :
    IsLeast {r : ℕ | SymmetricFactors (distance n) r} (prediction n) := by
  refine ⟨upper_distance n hn,?_⟩
  intro r hr
  obtain ⟨B,M,hb,hs,hm,he⟩ := SymmetricFactors.matrices hr
  exact lower_distance hn hb hs hm he

end RankCompetition.NR01.Transfer
