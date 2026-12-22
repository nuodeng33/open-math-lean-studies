module

public import ShiftProfiles.Finite

@[expose] public section
namespace MultiplicationBudget.ShiftProfiles
open Polynomial CutRanks Variations
noncomputable section

open Filter

def profit (γ : ℝ) (l : ℕ) := (l:ℝ)/(2*(l+2))*(1-8*γ)-2*γ

structure Choice (c γ C β δ : ℝ) (l j : ℕ) : Prop where
  pos : 0 < γ
  small : γ < 1/20
  length : 0 < l
  large : 0 < C
  credit : 8 ≤ γ*C
  bias : (l:ℝ)*(5*(C+1)+4) < j*γ
  ratio : 1 < β
  root : β^(l+2) = 2
  tiny : 0 < δ
  least : δ < 1
  margin : (1+δ)*β^(l+1) ≤ 2*(1-δ)
  win : c < profit γ l

variable {c γ C β δ : ℝ} {l j : ℕ}

lemma profitable (hc : c < 1/2) :
    ∃ γ : ℝ, ∃ l : ℕ, 0 < γ ∧ γ < 1/20 ∧ 0 < l ∧ c < profit γ l := by
  obtain ⟨γ,pg,room⟩ := exists_between (show (0:ℝ) < min (1/20) ((1/2-c)/8) from
    lt_min (by norm_num) (by linarith))
  obtain ⟨small,le⟩ := lt_min_iff.mp room
  obtain ⟨l,hl⟩ := exists_nat_gt (1/γ)
  have pos : 0 < (l:ℝ) := lt_trans (by positivity) hl
  refine ⟨γ,l,pg,small,by exact_mod_cast pos,?_⟩
  have h : (1:ℝ)/2-γ < l/(2*((l:ℝ)+2)) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith only [(div_lt_iff₀ pg).mp hl,pg]
  unfold profit
  nlinarith only [mul_lt_mul_of_pos_right h (show 0 < 1-8*γ by linarith),sq_nonneg γ,le,pg]

lemma ratio_exists (l : ℕ) : ∃ β : ℝ, 1 < β ∧ β^(l+2)=2 := by
  let t := ((l+2:ℕ):ℝ)
  have pt : 0 < t := by unfold t;positivity
  refine ⟨(2:ℝ)^(1/t),Real.one_lt_rpow (by norm_num) (by positivity),?_⟩
  rw [←Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),one_div,inv_mul_cancel₀ pt.ne',Real.rpow_one]

lemma margin_exists (b : 1 < β) (root : β^(l+2) = 2) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ (1+δ)*β^(l+1) ≤ 2*(1-δ) := by
  have p : 0 < β+1 := by linarith
  let δ := (β-1)/(β+1)
  have pd : 0 < δ := div_pos (by linarith) p
  have small : δ < 1 := (div_lt_iff₀ p).mpr (by linarith)
  have eq : 1+δ = β*(1-δ) := by
    unfold δ
    field_simp
    ring
  refine ⟨δ,pd,small,?_⟩
  rw [eq,mul_right_comm,←pow_succ',root]

theorem choose (hc : c < 1/2) : ∃ γ C β δ l j, Choice c γ C β δ l j := by
  obtain ⟨γ,l,pg,small,len,win⟩ := profitable hc
  let C := 8/γ
  have cp : 0 < C := by unfold C; positivity
  have credit : 8 ≤ γ*C := by unfold C; field_simp;exact le_rfl
  obtain ⟨j,hj⟩ := exists_nat_gt ((l:ℝ)*(5*(C+1)+4)/γ)
  obtain ⟨β,b,root⟩ := ratio_exists l
  obtain ⟨δ,pd,lt,margin⟩ := margin_exists b root
  exact ⟨γ,C,β,δ,l,j,pg,small,len,cp,credit,(div_lt_iff₀ pg).mp hj,b,root,pd,lt,margin,win⟩

end
end MultiplicationBudget.ShiftProfiles
