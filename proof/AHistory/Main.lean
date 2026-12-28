module

public import AHistory.Equal

/-! The exhaustive first/second alternative of MEAN-PAIR §1 under arbitrary intermediate degrees. -/
@[expose] public section
namespace MultiplicationBudget.ABCCommon
open Polynomial
noncomputable section

variable {P Q D F G M N H T f g p q x y w : ℝ[X]} {n m j k : ℕ} {V W : Space ℝ}
  {a b c d e : ℝ}

lemma high_fresh (hv : Cap V 8)
    (hM : M ∈ addRow (addRow V p) q) (hD : D ∈ addRow (addRow V p) q)
    (em : M.natDegree = 16) (ed : D.natDegree = 12) : q ∉ addRow V p := by
  intro h
  have incl : addRow (addRow V p) q ≤ addRow V p := extendRow h le_rfl
  have := full_deg hv (incl hM) (by omega)
  have := full_deg hv (incl hD) (by omega)
  omega

theorem Pair.alternative (h : Pair M D) (hm : M.Monic) (hd : D.Monic)
    (em : M.natDegree = 16) (ed : D.natDegree = 12) : First M D ∨ Second M D := by
  obtain ⟨Z,z,hM,hD⟩ := h
  cases z with
  | @step _ W x y run hx hy =>
    cases run with
    | @step _ V f g h3 hf hg =>
      have cap : Cap V 8 := h3.cap
      have hc := fourth_bounds cap hM hD em ed
      have fresh := high_fresh cap hM hD em ed
      have hh := pair_cap cap hM hD (by omega) (by omega)
      have h16 := hh _ (newRow _ _)
      have hp := effective hx hy fresh
      have hxy := natDegree_mul (show x ≠ 0 by intro hz;rw [hz,natDegree_zero] at hp;omega)
        (show y ≠ 0 by intro hz;rw [hz,natDegree_zero] at hp;omega)
      rcases old_or_deg cap (by omega) hx with hx'|hx' <;>
        rcases old_or_deg cap (by omega) hy with hy'|hy'
      · exact .inr (two_old h3 hf hg hx' hy' hM hD hm hd em ed)
      · exact .inl (first_ordered (h3.step hf hg)
          (via_order hx hy (by omega) (by decide) (by decide)) hM hD hm hd em ed)
      · exact .inl (first_ordered (h3.step hf hg)
          (via_order hx hy (by omega) (by decide) (by decide)) hM hD hm hd em ed)
      omega

end
end MultiplicationBudget.ABCCommon
