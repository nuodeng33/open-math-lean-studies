module

public import PairC.SquareClosure

/-! PAIR-CHARTS. Independent coordinates of the 12+12 chart. Auxiliary slots are j,c₀,f₀,r,s, in that order. -/
@[expose] public section
namespace MultiplicationBudget.PairC
open Filter Topology Set ABCCommon
noncomputable section

abbrev Aux := Fin 5 → ℝ
abbrev Data := Base × Aux × Six

def sums (p : Base) (a : Aux) (b : ℝ) : Four :=
  ![a 0,b,a 1+b*p 2,a 2+b*p 3]

def cross (p : Base) (a : Aux) (b : ℝ) : Aux :=
  ![a 0,a 1,a 2,-p 4*b,-p 7*b]

def trial (p : Base) (a : Aux) (N : Six) (b : ℝ) : Six :=
  q p (sums p a b) - (4:ℝ) • (N - b • Z p)

def restore (p : Base) (a : Aux) (b : ℝ) (K : Six) : Six :=
  b • Z p + (4:ℝ)⁻¹ • (q p (sums p a b)-K)

def record (p : Base) (a : Aux) (b : ℝ) (K : Six) : Data :=
  (p,cross p a b,restore p a b K)

def Cross (y : Data) (b : ℝ) : Prop :=
  y.2.1 3 = -y.1 4*b ∧ y.2.1 4 = -y.1 7*b

def finiteTrial (y : Data) (b : ℝ) : Prop :=
  Cross y b ∧ Test y.1 (trial y.1 y.2.1 y.2.2 b)

def atInfinity (y : Data) : Prop := y.1 4 = 0 ∧ y.1 7 = 0 ∧ y.1 2 = 0 ∧ y.1 3 = 0

def criterion (y : Data) : Prop := (∃ b, finiteTrial y b) ∨ atInfinity y

def raw : Set Data :=
  {y | ∃ b, Cross y b ∧ Square y.1 (trial y.1 y.2.1 y.2.2 b)}

def regular : Set Data := {y | y ∈ raw ∧ y.1 4 ≠ 0}

variable {p : Base} {K N : Six} {x : Four} {a : Aux} {j b r s t : ℝ} {y : Data}

lemma restore_trial (p : Base) (a : Aux) (N : Six) (b : ℝ) :
    restore p a b (trial p a N b) = N := by
  ext i
  simp only [restore,trial,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul]
  ring

lemma trial_restore (p : Base) (a : Aux) (K : Six) (b : ℝ) :
    trial p (cross p a b) (restore p a b K) b = K := by
  have hs : sums p (cross p a b) b = sums p a b := rfl
  ext i
  simp only [restore,trial,hs,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul]
  ring

lemma record_id (h : Cross y b) : record y.1 y.2.1 b (trial y.1 y.2.1 y.2.2 b) = y := by
  have he : cross y.1 y.2.1 b = y.2.1 := by
    ext i
    fin_cases i <;> simp [cross,h.1,h.2]
  rw [record,he,restore_trial]

lemma record_square (p : Base) (a : Aux) (b : ℝ) (x : Four) :
    record p a b (q p x) ∈ raw := by
  refine ⟨b,⟨rfl,rfl⟩,x,?_⟩
  exact (trial_restore p a (q p x) b).symm

end
end MultiplicationBudget.PairC
