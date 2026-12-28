module

public import AScalar.Center
public import PairPrefix.Quartic

/-! MEAN-PAIR §4. Eliminating constants from the fourth and fifth quartic operands. -/
@[expose] public section
namespace MultiplicationBudget.AScalar
open Polynomial ABCCommon MeanPair
noncomputable section

variable {H D M Q S f g w p q F G : ℝ[X]} {a b c d e z μ κ α t : ℝ}
  {U V W Y : Space ℝ} {m n : ℕ}


lemma quart_row (hf : f ∈ U) (hg : g ∈ E) (mg : g.Monic) (dg : g.natDegree = 4) :
    ∃ d e, addRow U (f*g) = addRow U (f*quart d e) := by
  have h : Centered 4 g := ⟨.of_monic mg dg,PairPrefix.E_cubic hg⟩
  refine ⟨g.coeff 2,g.coeff 1,sameRow ?_⟩
  rw [←mul_sub,sub_eq_iff_eq_add'.mpr (quart_expansion h),mul_comm]
  exact cMul _ hf

lemma oct_cap (hh : Centered 8 H) : Cap (addRow E H) 8 :=
  (three hh.toTop.monic hh.toTop.degree hh.center).cap

lemma oct_cut (hh : Centered 8 H) (hg : g ∈ addRow E H) (dg : g.natDegree = 4) :
    g ∈ E :=
  cut grow_E.cap (by rw [hh.toTop.degree];decide) hg
    (by rw [hh.toTop.degree,dg];decide)

lemma ordinary_four (hh : Centered 8 H) (h : Via (addRow E H) 8 4 V) :
    ∃ f d e, Centered 8 f ∧ addRow E f = addRow E H ∧
      V = addRow (addRow E f) (f*quart d e) := by
  obtain ⟨f,hf,g,hg,mf,mg,df,dg,rfl⟩ := h
  have he := high_rep grow_E.cap hf (by rw [df];decide) mf hh.toTop.monic
  have hz := equal_rows ((grow_E.cap _ he).trans_lt (by decide : 2^2 < 7))
  obtain ⟨d,e,hde⟩ := quart_row hf (oct_cut hh hg dg) mg dg
  exact ⟨f,d,e,⟨.of_monic mf df,hz.trans hh.center⟩,sameRow he,
    by rw [sameRow he];exact hde⟩

lemma ordinary_five (hh : Centered 8 H) (hd : Centered 12 D)
    (h : Via (addRow (addRow E H) D) 12 4 W) :
    ∃ s f a b, f ∈ E ∧ W = addRow (addRow (addRow E H) D)
      ((D+C s*H+f)*quart a b) := by
  obtain ⟨F,hF,g,hg,mF,mg,dF,dg,rfl⟩ := h
  have hD := high_rep (oct_cap hh) hF (by omega) mF hd.toTop.monic
  obtain ⟨f,hf,s,he⟩ := splitRow hD
  have hu := cut (oct_cap hh) (by rw [hd.toTop.degree];decide) hg
    (by rw [hd.toTop.degree,dg];decide)
  obtain ⟨a,b,hq⟩ := quart_row hF (oct_cut hh hu dg) mg dg
  have hs : F = D+C s*H+f := by
    rw [smul_eq_C_mul] at he
    rw [sub_eq_iff_eq_add.mp he]
    ring
  exact ⟨s,f,a,b,hf,by rw [hq,hs]⟩

end
end MultiplicationBudget.AScalar
