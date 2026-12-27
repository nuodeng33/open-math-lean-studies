import SecondPoleLinkMass

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB MultiplicationBudget.StagesB
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 28000

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]

/-- Compare the deficiency 2, 4, 6 coordinates without adjoining
roots. Priority is given to a, followed by f. -/
def peakTen (a d f : Γ) : Prop := 1<a ∧ d≤a^2 ∧ f≤a^3
def peakSix (a d f : Γ) : Prop := 1<f ∧ a^3<f ∧ d^3≤f^2
def peakEight (a d f : Γ) : Prop := 1<d ∧ a^2<d ∧ f^2<d^3

theorem peak_growth (a d f : Γ) (h : ¬(a≤1 ∧ d≤1 ∧ f≤1)) :
    peakTen a d f ∨ peakSix a d f ∨ peakEight a d f := by
  have root (u v : Γ) (m : ℕ) (e : u^m<v^m) : u<v := by
    by_contra! k
    exact e.not_ge (pow_le_pow_left₀ zero_le k m)
  by_cases hd : d≤a^2
  · by_cases hf : f≤a^3
    · left
      refine ⟨?_,hd,hf⟩
      by_contra! ha
      exact h ⟨ha,hd.trans (pow_le_one₀ zero_le ha),hf.trans (pow_le_one₀ zero_le ha)⟩
    have ha : a^3<f := lt_of_not_ge hf
    right
    left
    have hdf : d^3≤f^2 := by
      refine (pow_le_pow_left₀ zero_le hd 3).trans ?_
      rw [←pow_mul,show 2*3=3*2 by decide,pow_mul]
      exact pow_le_pow_left₀ zero_le ha.le _
    refine ⟨?_,ha,hdf⟩
    by_contra! hf'
    have ha' : a≤1 := (root a 1 3 (by rw [one_pow];exact ha.trans_le hf')).le
    exact h ⟨ha',hd.trans (pow_le_one₀ zero_le ha'),hf'⟩
  have ha : a^2<d := lt_of_not_ge hd
  rcases le_or_gt (d^3) (f^2) with hf|hf
  · right
    left
    have haf : a^3<f := by
      apply root _ _ 2
      rw [←pow_mul,show 3*2=2*3 by decide,pow_mul]
      exact (pow_lt_pow_left₀ ha zero_le (by decide : (3:ℕ)≠0)).trans_le hf
    refine ⟨?_,haf,hf⟩
    by_contra! hl
    have ha' : a≤1 := (root a 1 3 (by rw [one_pow];exact haf.trans_le hl)).le
    have hd' : d≤1 := by
      by_contra! e
      exact (one_lt_pow₀ e (by decide : (3:ℕ)≠0)).not_ge
        (hf.trans (pow_le_one₀ zero_le hl))
    exact h ⟨ha',hd',hl⟩
  right
  right
  refine ⟨?_,ha,hf⟩
  by_contra! hd'
  have ha' : a≤1 := (root a 1 2 (by rw [one_pow];exact ha.trans_le hd')).le
  have hf' : f≤1 :=
    (root f 1 2 (by rw [one_pow];exact hf.trans_le (pow_le_one₀ zero_le hd'))).le
  exact h ⟨ha',hd',hf'⟩

theorem peak_disjoint (a d f : Γ) :
    (peakTen a d f → ¬peakSix a d f ∧ ¬peakEight a d f) ∧
    (peakSix a d f → ¬peakEight a d f) :=
  ⟨fun t=>⟨fun s=>s.2.1.not_ge t.2.2,fun e=>e.2.1.not_ge t.2.1⟩,
   fun s e=>e.2.2.not_ge s.2.2⟩

#print axioms peakTen
#print axioms peakSix
#print axioms peakEight
#print axioms peak_growth
#print axioms peak_disjoint
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
