module

public import MeanPair.Corrections
public import ABCCommon.Solve
public import ABCCommon.Cap

/-! MEAN-PAIR. The two prescribed histories and exact ordinary row identities. -/
@[expose] public section
namespace MultiplicationBudget.MeanPair
open Polynomial ABCCommon
noncomputable section

def Fifth (m n : ℕ) (M D : ℝ[X]) :=
  ∃ H : ℝ[X], Centered 8 H ∧ Grow 4 (addRow (addRow E H) D) ∧
    ∃ f ∈ addRow (addRow E H) D, ∃ g ∈ addRow (addRow E H) D,
      f.natDegree = m ∧ g.natDegree = n ∧
      M ∈ addRow (addRow (addRow E H) D) (f*g)

def stem (u v w : ℝ) : ℝ[X] := X^8 + C u*X^6 + C v*X^5 + C w*X^3

variable {m n k i : ℕ} {M D S T L A U V p q : ℝ[X]}

variable {a b d e u v w z μ : ℝ} {H Y r f g P Q : ℝ[X]}

lemma Fifth.pair (h : Fifth m n M D) : Pair M D := by
  obtain ⟨H,_,run,f,hf,g,hg,_,_,hm⟩ := h
  exact ⟨_,run.step hf hg,hm,oldRow (newRow _ _)⟩

lemma quart_center (a b : ℝ) : Centered 4 (quart a b) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · unfold quart;compute_degree!
  all_goals norm_num [quart,coeff_X_pow]

lemma quart_expansion (h : Centered 4 L) : L = quart (L.coeff 2) (L.coeff 1)+C (L.coeff 0) := by
  have hl : L.coeff 3 = 0 := h.center
  ext i
  by_cases hi : i ≤ 4
  · interval_cases i <;> norm_num [quart,coeff_X_pow,h.coeff,hl]
  simp [quart,coeff_C,coeff_X_pow,coeff_X,show i ≠ 0 by omega,show i ≠ 1 by omega,
    show i ≠ 2 by omega,show i ≠ 4 by omega,coeff_eq_zero_of_natDegree_lt (by have := h.cap;omega : L.natDegree < i)]

lemma stem_center (u v w : ℝ) : Centered 8 (stem u v w) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · unfold stem;compute_degree!
  all_goals norm_num [stem,coeff_X_pow]

lemma mul_quart (H : ℝ[X]) (a b : ℝ) :
    H*quart a b = H*X^4 + C a*(H*X^2) + C b*(H*X^1) := by
  unfold quart
  ring

lemma mul_high (hc : Centered 8 H) (a b : ℝ) : Centered 12 (H*quart a b) := by
  have h := quart_center a b
  refine ⟨hc.toTop.mul h.toTop,?_⟩
  exact (hc.toTop.second h.toTop (by decide) (by decide)).trans (by rw [hc.center,h.center,add_zero])

lemma high_diff (hp : Centered 12 p) (hq : Centered 12 q) :
    (p-q).natDegree ≤ 10 := by
  have h := (natDegree_sub_le ..).trans (max_le hp.cap hq.cap)
  exact reduce_row (reduce_row h (by rw [coeff_sub,hp.coeff,hq.coeff,sub_self]))
    (by rw [coeff_sub,hp.center,hq.center,sub_self])

lemma three_high (hp : p.natDegree ≤ 10) (h₁ : p.coeff 10 = 0)
    (h₂ : p.coeff 9 = 0) (h₃ : p.coeff 7 = 0) :
    p.natDegree ≤ 8 ∧ p.coeff 7 = 0 :=
  ⟨reduce_row (reduce_row hp h₁) h₂,h₃⟩

end
end MultiplicationBudget.MeanPair
