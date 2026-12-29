module

public import RankCompetition.TR05.JetClusterEdgeOddData

/-!
The overlap of two successive high rows has no incoming secondary block.
All other rows can pay the same upper bound on their secondary cost.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Cluster.EdgeOdd.Rows

variable {A q s : ℕ} (c : Rows A q s)

theorem before (i : Fin A) :
    (c.rotate.symm i).val = if i.val < c.l then i.val+s else i.val-c.l := rfl

theorem after (i : Fin A) :
    (c.rotate i).val = if i.val < s then i.val+c.l else i.val-s := rfl

theorem small (i : Fin A) : c.size i ≤ q+1 := by
  unfold size
  split <;> omega

theorem limits (i : Fin A) : c.width i ≤ q ∧ c.cost i+s ≤ q+1 := by
  have := c.fit
  have := c.sum
  have := c.hq
  by_cases hz : i = c.shared
  · subst i
    simp [width,cost,receives,shared]
    omega
  by_cases hr : c.receives i <;> simp [width,cost,hr,hz] <;> omega

theorem space (i : Fin A) :
    A*q+s-c.size i + c.size (c.rotate.symm i)^2 + c.cost i ≤
      (2*q+1-c.size i)*(2*q+A-c.size i)+c.charge (c.rotate.symm i) := by
  have ha := c.ha
  have hl := c.low
  have hs := c.short
  have hsum := c.sum
  have hq := c.hq
  have hcost := (c.limits i).2
  have hr : q+1 ≤ A*q+s := by nlinarith
  have h₀ := Nat.sub_add_cancel hr
  have h₁ := Nat.sub_add_cancel (show q ≤ A*q+s by omega)
  have h₂ : 2*q+1-(q+1)=q := by omega
  have h₃ := congrArg (fun z => q*z) (show 2*q+A-(q+1)+1=q+A by omega)
  by_cases h : i.val < c.l
  · have hs₀ : c.size i = q := ite_eq_left h
    have hs₁ : c.size (c.rotate.symm i) = q+1 := by
      simp only [size,before,h,ite_true]
      split <;> omega
    have hn : ¬ c.sends (c.rotate.symm i) := by
      simp only [sends,before,h,ite_true]
      omega
    rw [hs₀,charge,ite_eq_right hn,hs₁,show 2*q+1-q=q+1 by omega,
      show 2*q+A-q=q+A by omega]
    nlinarith only [h₁,hcost,ha]
  rw [show c.size i = q+1 from ite_eq_right h,h₂,charge]
  by_cases hi : i.val < 2*c.l
  · have hs₁ : c.size (c.rotate.symm i) = q := by
      simp only [size,before,h,ite_false]
      split <;> omega
    have hn : ¬ c.sends (c.rotate.symm i) := by
      simp only [sends,before,h,ite_false]
      omega
    rw [ite_eq_right hn,hs₁]
    nlinarith only [h₀,h₃,hcost]
  have hs₁ : c.size (c.rotate.symm i) = q+1 := by
    simp only [size,before,h,ite_false]
    split <;> omega
  have hn : c.sends (c.rotate.symm i) := by
    simp only [sends,before,h,ite_false]
    omega
  have hz : c.cost i = 0 := by
    have := c.bound
    have hr' : ¬ c.receives i := by unfold receives; omega
    have hz' : i ≠ c.shared := by
      intro he
      have he' : i.val = 0 := congrArg Fin.val he
      omega
    simp [cost,hr',hz']
  rw [ite_eq_left hn,hs₁,hz]
  nlinarith only [h₀,h₃,c.save]

theorem bounds (i : Fin A) :
    c.size i ≤ 2*q+1 ∧ c.size i + c.size (c.rotate.symm i) ≤ 2*q+A ∧
    c.width i ≤ 2*q+1-c.size i ∧
    A*q+s-c.size i + c.size (c.rotate.symm i)^2 + c.cost i ≤
      (2*q+1-c.size i)*(2*q+A-c.size i)+c.charge (c.rotate.symm i) := by
  have := c.small i
  have := c.small (c.rotate.symm i)
  have := c.ha
  have := (c.limits i).1
  exact ⟨by omega,by omega,by omega,c.space i⟩

end RankCompetition.TR05.Jet.Cluster.EdgeOdd.Rows
