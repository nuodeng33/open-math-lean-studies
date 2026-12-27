module

public import LogRank.SparseIteration

/-! On every current rank range there is a uniform deterministic
halving step. The two participants need not agree on the surviving
rectangle before inspecting the public table. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SparsePhase

open SignTest
variable {R j c : ℕ}

theorem strips (hr : 4 ≤ R) (hj : R ≤ 4^j+1) :
    StripStep R ((R+1)/2) (2^(areaCost (j+1)+4)) := by
  have hh : R+1 ≤ 4^(j+1) := by
    have : 0 < 4^j := by positivity
    rw [pow_succ]
    omega
  intro X Y _ _ f hf
  apply or_iff_not_imp_left.mpr
  intro hn
  obtain ⟨A,hA⟩ := not_forall.mp hn
  have ha : A.Nonempty := by
    by_contra he
    exact hA (empty_side _ _ _ he)
  intro D
  by_cases hd : D.Nonempty
  · let _ := ha.to_subtype
    let _ := hd.to_subtype
    have hx : (bitMatrix (block f A D)).rank ≤ R :=
      (rank_pullInputs f (Subtype.val : ↥A → X) (Subtype.val : ↥D → Y)).trans hf
    exact (split_sides hr hf A D ha hd (patch hx hh)).resolve_left hA
  exact empty_side _ _ _ hd

def bitCost (j : ℕ) := 50008*2^j

theorem totals (hj : R ≤ 4^j+1) :
    areaCost (j+1)+4+height R ≤ bitCost j := by
  have hh : height R ≤ 2*j+2 := by
    have he : 4^j = 2^(2*j) := (pow_mul 2 2 j).symm
    rw [he] at hj
    exact (height_mono hj).trans (height_level _)
  have : j < 2^j := Nat.lt_two_pow_self
  unfold bitCost areaCost
  rw [pow_succ]
  omega

theorem half (hr : 4 ≤ R) (hj : R ≤ 4^j+1)
    (next : AllBelow ((R+1)/2) c) : AllBelow R (bitCost j+c) := by
  apply (strips hr hj).compute (Nat.two_pow_pos _) _ next
  apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) (totals hj))
  rw [pow_add _ (areaCost (j+1)+4)]
  exact Nat.mul_le_mul_left _ (lt_two_height _)

end LogRank.SparsePhase
