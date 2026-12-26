import DyadicJet
namespace ChapterSixVolume
noncomputable section
variable {ι κ:Type*} [Fintype ι] [Fintype κ]
def DyadicJet.totalBound (D:DyadicJet ι κ):ℤ := D.c.absUpper+D.normA+D.normOther
theorem DyadicJet.eval_sound_bound {S:ℤ} (hS:0<S) {D:DyadicJet ι κ} {x:TaylorModel ι κ} (h:D.Sound S x) (v:ι→ℝ) (u:κ→ℝ) (hv:∀i,|v i| ≤ 1) (hu:∀k,|u k| ≤ 1) : |x.eval v u| ≤ (D.totalBound:ℝ)/S := by
  have hs:0<(S:ℝ):=by exact_mod_cast hS
  have hc:|x.c| ≤ (D.c.absUpper:ℝ)/S:=(le_div_iff₀ hs).mpr (by simpa [mul_comm] using DyadicIvl.absUpper_boundScaled hS h.1)
  refine (x.abs_eval v u hv hu).trans ?_
  have ha:=DyadicJet.normA_sound hS h
  have hb:=DyadicJet.normOther_sound hS h
  unfold DyadicJet.totalBound; push_cast; rw [add_div,add_div]
  exact add_le_add (add_le_add hc ha) hb

theorem DyadicJet.eval_pos_guard {S:ℤ} (hS:0<S) {D:DyadicJet ι κ} {x:TaylorModel ι κ} (h:D.Sound S x) (v:ι→ℝ) (u:κ→ℝ) (hv:∀i,|v i| ≤ 1) (hu:∀k,|u k| ≤ 1) (hg:D.normA+D.normOther<D.c.lo) : 0<x.eval v u := by
  have hs:0<(S:ℝ):=by exact_mod_cast hS
  have hl:((D.c.lo:ℤ):ℝ)/S ≤ x.c:=(div_le_iff₀ hs).mpr (by simpa [mul_comm] using h.1.1)
  have ha:=DyadicJet.normA_sound hS h; have hb:=DyadicJet.normOther_sound hS h
  have hlA:=x.abs_linear v hv; have hlB:=x.abs_other v u hv hu
  have hgg:((D.normA:ℝ)/S+(D.normOther:ℝ)/S)<(D.c.lo:ℝ)/S:=by rw [←add_div]; apply div_lt_div_of_pos_right _ hs; exact_mod_cast hg
  unfold TaylorModel.eval
  linarith [(neg_abs_le (x.linear v)),(neg_abs_le (x.quadratic v+x.tails u))]

theorem DyadicJet.eval_neg_guard {S:ℤ} (hS:0<S) {D:DyadicJet ι κ} {x:TaylorModel ι κ} (h:D.Sound S x) (v:ι→ℝ) (u:κ→ℝ) (hv:∀i,|v i| ≤ 1) (hu:∀k,|u k| ≤ 1) (hg:D.c.hi< -(D.normA+D.normOther)) : x.eval v u<0 := by
  have hs:0<(S:ℝ):=by exact_mod_cast hS
  have hl:x.c ≤ (D.c.hi:ℝ)/S:=(le_div_iff₀ hs).mpr (by simpa [mul_comm] using h.1.2)
  have ha:=DyadicJet.normA_sound hS h; have hb:=DyadicJet.normOther_sound hS h
  have hlA:=x.abs_linear v hv; have hlB:=x.abs_other v u hv hu
  have hgg:(D.c.hi:ℝ)/S< -((D.normA:ℝ)/S+(D.normOther:ℝ)/S):=by rw [←add_div,←neg_div]; apply div_lt_div_of_pos_right _ hs; exact_mod_cast hg
  unfold TaylorModel.eval
  linarith [(le_abs_self (x.linear v)),(le_abs_self (x.quadratic v+x.tails u))]
#print axioms DyadicJet.eval_sound_bound
#print axioms DyadicJet.eval_pos_guard
#print axioms DyadicJet.eval_neg_guard
end
end ChapterSixVolume
