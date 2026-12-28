module

public import PairBReal.Match

/-! PAIR-CHARTS. The two residual degree caps with the missing fifteenth and seventh rows. -/
@[expose] public section
namespace MultiplicationBudget.PairBReal
open Filter Topology Set ABCCommon Polynomial PairB PairPrefix
noncomputable section

variable {p : Base} {u v : Four} {y : Data}
  {f g G D : ℝ[X]} {a b c d e h j k : ℝ}

lemma old_missing (h : f ∈ U p) : f.coeff 7 = 0 := by
  obtain ⟨g,hg,b,rfl⟩ := splitRow h
  have he : g.natDegree ≤ 4 := grow_E.cap _ hg
  simp [smul_eq_C_mul,H_seventh,coeff_eq_zero_of_natDegree_lt (he.trans_lt (by decide : 4 < 7))]

lemma agrees {n : ℕ} (h : (f-g).natDegree ≤ n-4) (ha : 5 ≤ n)
    (hs : (f-g).coeff (n-5) = 0) :
    f.coeff (n-2) = g.coeff (n-2) ∧ f.coeff (n-3) = g.coeff (n-3) ∧
    drop5 f n = drop5 g n := by
  have h₂ := coeff_eq_zero_of_natDegree_lt (show (f-g).natDegree < n-2 by omega)
  have h₃ := coeff_eq_zero_of_natDegree_lt (show (f-g).natDegree < n-3 by omega)
  simp only [coeff_sub,sub_eq_zero] at h₂ h₃ hs
  exact ⟨h₂,h₃,by rw [drop5,drop5,h₂,h₃,hs]⟩

theorem Fits.matches (h : Fits y G D) : Matches G D y.1 := by
  obtain ⟨u,hu⟩ := aux_exists h.1
  have he := realized_range y.1 y.2 u
  rw [hu,completed,←sub_sub,add_sub_cancel] at he
  obtain ⟨ga,gb,gc⟩ := agrees (n := 20) he.1 (by decide) he.2
  obtain ⟨da,db,dc⟩ := agrees (n := 12) (cap_U _ _ h.2) (by decide) (old_missing h.2)
  exact ⟨ga,gb,gc,da,db,dc⟩

lemma residual {n : ℕ} (hf : Head n f) (hg : Head n g)
    (h₂ : f.coeff (n-2) = g.coeff (n-2)) (h₃ : f.coeff (n-3) = g.coeff (n-3))
    (h₅ : drop5 f n = drop5 g n) :
    (f-g).natDegree ≤ n-4 ∧ (f-g).coeff (n-5) = 0 := by
  constructor
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [coeff_sub,sub_eq_zero]
    by_cases h : i ≤ n
    · have hh : i = n ∨ i = n-1 ∨ i = n-2 ∨ i = n-3 := by omega
      rcases hh with rfl|rfl|rfl|rfl
      · rw [hf.top,hg.top]
      · rw [hf.center,hg.center]
      · exact h₂
      exact h₃
    rw [hf.coeff_zero (by omega),hg.coeff_zero (by omega)]
  rw [drop5,drop5,h₂,h₃,sub_left_inj] at h₅
  rw [coeff_sub,sub_eq_zero];exact h₅

lemma Matches.primary (h : Matches G D p) (hg : Head 20 G) :
    (G-core p).natDegree ≤ 16 ∧ (G-core p).coeff 15 = 0 :=
  residual hg ((T_head p).mul (H_head p) (by decide) (by decide)) h.g₂ h.g₃ h.g₅

lemma Matches.secondary (h : Matches G D p) (hd : Head 12 D) :
    (D-T p).natDegree ≤ 8 ∧ (D-T p).coeff 7 = 0 :=
  residual hd (T_head p) h.d₂ h.d₃ h.d₅

end
end MultiplicationBudget.PairBReal
