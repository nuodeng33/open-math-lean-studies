import KSFinalUcSpare

namespace KSFinal
noncomputable section
namespace UniversalCost
open Rounding SurfaceBridge Helly Surface CellCost Dyadic.Fermat Dyadic.Fermat.Letter

open scoped Classical
variable {a r N : ℕ} {W : Tag r→Word}

theorem extend_spot (j : Tag r) (e : ℕ) (he : e<2*r+2) :
    score (extend j) (spot r e)=score (shade j) (spot r e) := by
  have hn : road r e≠extra r := by
    intro h
    have hh := congrArg pathIndex h
    rw [path_index _ _ (by omega),extra_index] at hh
    omega
  rw [spot,unit_score,unit_score,extend,ite_eq_right hn]

theorem extend_piece (i j : Tag r) :
    score (extend j) (piece r i)=score (shade j) (piece r i) := by
  have hi : i.val<r+2 := i.isLt
  unfold piece
  split
  · exact extend_spot _ _ (by omega)
  split
  · exact extend_spot _ _ (by omega)
  rw [score_add,score_add,extend_spot _ _ (by omega),extend_spot _ _ (by omega)]

def label (j : Tag r) : Price (r+2) := tariff (extend j) (valid j)

theorem label_anchor (j : Tag r) : quote (label j) (anchor r)=1 := by
  rw [label,tariff_value,anchor_pay,Int.cast_one]

theorem label_entry (h : Team r W) (j i : Tag r) :
    quote (label j) (W i)=if i=j then 0 else 1 := by
  rw [label,tariff_value,payoff_eq,(h i).2.2,extend_piece,shade_piece]
  split <;> simp

/-- A real distribution is allowed to use all labels. -/
abbrev Mix (r : ℕ) := {d : Tag r→ℝ // (∀ i,0≤d i) ∧ ∑ i,d i=1}

def pointMass (j : Tag r) : Mix r :=
  ⟨fun i => if i=j then 1 else 0,fun i => by by_cases he : i=j <;> simp [he],by simp⟩

def loss (d : Mix r) (v : Tag r→ℕ) := ∑ i, d.val i * (v i:ℝ)

theorem loss_single (j : Tag r) (v : Tag r→ℕ) : loss (pointMass j) v=(v j:ℝ) := by
  simp [loss,pointMass,ite_mul]

end UniversalCost
end
end KSFinal
