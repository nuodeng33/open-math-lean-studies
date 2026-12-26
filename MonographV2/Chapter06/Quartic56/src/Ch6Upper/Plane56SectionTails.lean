import Ch6Upper.Plane56SectionChart
import Ch6Upper.Plane56SectionModel
import Ch6Upper.CubicLineCert8
import Ch6Upper.Plane56LargeReadout
import Ch6Upper.Plane56Record
import Hist56.Canonical
import Hist56.PhysicalChain

/-! Horizontal tails in the actual history numbered 39. The local inverse
is used only at explicit, small rescaled targets. Monicity and the missing
degree-55 coefficient are restored before taking the horizontal section. -/
namespace Ch6Upper.Plane56.Intervals.Chart39
open Polynomial MultiplicationBudget Ch6Upper.CubicLine Ch6Upper.Dyadic224
open MF25.ChapterSix.Quartic MF25.ChapterSix.HistoryJets
open MF25.ChapterSix.PhysicalWord MF25.ChapterSix.RealHistory
open StructureCompetition.IsolatedGaps StructureCompetition.PencilSelection JetWords.LowPlane
noncomputable section
set_option maxHeartbeats 3800000
set_option maxRecDepth 24000

theorem history39 (p : ℝ[X]) (cent : Centered p)
    (tr : Word.Trace (inputs ℝ) pivots p) :
    ∃ v : Params, ZeroSlots 8 v ∧ Path39.output v = p ∧ originalGuard (.inl .h39) v := by
  have hd : p.natDegree < 57 := Nat.lt_succ_of_le cent.1
  have me : make (fun i : Fin 57 => p.coeff i.val) = p := make_inv hd
  have hw : word56 (originalWord (.inl .h39)) (fun i => p.coeff i.val) := by
    unfold word56
    rw [me]
    refine ⟨cent.2.1.trans_ne one_ne_zero,?_⟩
    have e : inputs ℝ = StructureCompetition.PencilSelection.initial := by
      change Submodule.span ℝ ({1,X} : Set ℝ[X]) = _
      rw [Submodule.span_insert]
    rw [e] at tr
    have record := tr.record GateHistory.start (by decide +kernel)
    rw [List.append_nil] at record
    exact record
  obtain ⟨v,hz,he,hg⟩ := canonical_target_of_history (.inl .h39) _ hw
  rw [me] at he
  exact ⟨v,hz,he,hg⟩

def scaledTarget (h : Upper) (t : ℝ) : VecN 55 := fun i =>
  if g : 5 ≤ i.val then h ⟨i.val-5,by omega⟩ / t^(56-i.val) else 0

theorem scaled_chart (h : Upper) {t : ℝ} (ht : t ≠ 0)
    (smallTarget : ∀ i, |scaledTarget h t i| ≤ rhoC8) :
    ∃ v : Params, ZeroSlots 8 v ∧ originalGuard (.inl .h39) v ∧
      MF25.ChapterSix.HistoryJets.normalized (Path39.output v) ∧
        projectBase (Path39.output v) = baseAt h (t^53) := by
  obtain ⟨ψ,inv⟩ := cubic8_analytic_inverse
  let z := ψ (scaledTarget h t)
  obtain ⟨_,eq,_,_,hk,_⟩ := inv _ smallTarget
  have pos : 0 < z 23 := (show (0:ℝ) < 1/8 by norm_num).trans hk
  have read (i : Fin 55) : (cubic8Poly z).coeff i.val =
      scaledTarget h t i + (if i.val = 3 then 1 else 0) := by
    have g : cubic8Map z i = scaledTarget h t i := congrFun eq i
    simp only [cubic8Map,coeff_sub,coeff_X_pow] at g
    exact sub_eq_iff_eq_add.mp g
  let p := JetWords.LowPlane.normalized (cubic8Poly z) t⁻¹
  have c : Centered p := centered_norm (p:=cubic8Poly z) (cubic8Poly_centered z) (inv_ne_zero ht)
  have tr : Word.Trace (inputs ℝ) pivots p :=
    ((chart_trace z pos).dilate (inv_ne_zero ht)).smul _
  obtain ⟨v,hz,he,hg⟩ := history39 p c tr
  refine ⟨v,hz,hg,?_⟩
  rw [he]
  refine ⟨c.2,?_⟩
  have coeff (i : Fin 55) : p.coeff i.val =
      (scaledTarget h t i + (if i.val = 3 then 1 else 0)) * t^(56-i.val) := by
    unfold p
    rw [normalized_coeff _ (inv_ne_zero ht) (by omega),read,inv_pow,div_inv_eq_mul]
  apply PiLp.ext
  intro i
  change (if i.val = 50 then p.coeff 3 else p.coeff (i.val+5)) =
    (if hi : i.val < 50 then h ⟨i.val,hi⟩ else t^53)
  by_cases hi : i.val < 50
  · rw [ite_eq_right (by omega),dite_eq_left hi,show p.coeff (i.val+5) = _ from coeff ⟨i.val+5,by omega⟩]
    simp only [scaledTarget,Nat.add_sub_cancel,dite_eq_left (by omega : 5 ≤ i.val+5),
      ite_eq_right (by omega : i.val+5 ≠ 3),add_zero,div_mul_cancel₀ _ (pow_ne_zero _ ht)]
  · rw [ite_eq_left (by omega),dite_eq_right hi]
    simpa [scaledTarget] using coeff 3

private theorem oddRoot (b : ℝ) : ∃ t : ℝ, t^53 = b := by
  have h := root_power b 53 (by decide)
  rcases le_or_gt 0 b with hb|hb
  · exact ⟨powerRoot b 53,h.trans (abs_of_nonneg hb)⟩
  · refine ⟨-powerRoot b 53,?_⟩
    rw [(show Odd 53 from ⟨26,rfl⟩).neg_pow,h,abs_of_neg hb,neg_neg]

def cut (M : ℝ) := (1+M/rhoC8)^53

theorem cubic_tails {M : ℝ} (hm : 0 ≤ M) (h : Upper) (hh : ∀ i, |h i| ≤ M)
    (b : ℝ) (hb : cut M < |b|) :
    ∃ v : Params, ZeroSlots 8 v ∧ originalGuard (.inl .h39) v ∧
      MF25.ChapterSix.HistoryJets.normalized (Path39.output v) ∧
        projectBase (Path39.output v) = baseAt h b := by
  obtain ⟨t,rfl⟩ := oddRoot b
  have pos : 0 < rhoC8 := by unfold rhoC8; positivity
  have large : 1+M/rhoC8 < |t| := by
    by_contra! le
    rw [abs_pow] at hb
    exact hb.not_ge (pow_le_pow_left₀ (abs_nonneg _) le 53)
  have one : 1 ≤ |t| := by linarith [div_nonneg hm pos.le]
  have nz : t ≠ 0 := abs_pos.mp (zero_lt_one.trans_le one)
  apply scaled_chart h nz
  intro i
  unfold scaledTarget
  split
  · rw [abs_div,abs_pow,div_le_iff₀ (pow_pos (abs_pos.mpr nz) _)]
    refine (hh _).trans ?_
    have pw := le_self_pow₀ one (show 56-i.val ≠ 0 by omega)
    rw [mul_comm,← div_le_iff₀ pos]
    linarith
  · rw [abs_zero];exact pos.le

theorem raw_tails (h : Upper) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ b, R < |b| → baseAt h b ∈ horizontalBases := by
  let M := ∑ i : Fin 50, |h i|
  have hm : 0 ≤ M := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hh (i : Fin 50) : |h i| ≤ M :=
    Finset.single_le_sum (f:=fun j : Fin 50 => |h j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  refine ⟨cut M,by unfold cut rhoC8; positivity,?_⟩
  intro b hb
  obtain ⟨v,_,_,norm,base⟩ := cubic_tails hm h hh b hb
  exact ⟨project (Path39.output v),⟨.h39,v,norm,rfl⟩,base⟩

#print axioms history39
#print axioms scaled_chart
#print axioms cubic_tails
#print axioms raw_tails
end
end Ch6Upper.Plane56.Intervals.Chart39

namespace Ch6Upper.Plane56.Intervals
open Set MF25.ChapterSix.Quartic MF25.ChapterSix.HistoryJets
noncomputable section

theorem horizontal_bounded (h : Upper) :
    BddBelow (horizSlice h)ᶜ ∧ BddAbove (horizSlice h)ᶜ := by
  obtain ⟨R,_,tails⟩ := Chart39.raw_tails h
  have bound : (horizSlice h)ᶜ ⊆ Icc (-R) R := by
    intro b outside
    exact abs_le.mp (le_of_not_gt fun out => outside (subset_closure (tails b out)))
  exact ⟨bddBelow_Icc.mono bound,bddAbove_Icc.mono bound⟩

theorem horizontal_interval {h : Upper} {b : ℝ} (hb : b ∉ horizSlice h) :
    vacancy h b = Ioo (sInf (vacancy h b)) (sSup (vacancy h b)) ∧
    sInf (vacancy h b) < sSup (vacancy h b) := by
  obtain ⟨op,co⟩ := vacancy_properties h b
  obtain ⟨lo,hi⟩ := horizontal_bounded h
  have sub : vacancy h b ⊆ (horizSlice h)ᶜ := connectedComponentIn_subset _ _
  exact open_interval op co.isPreconnected ⟨b,mem_connectedComponentIn hb⟩
    (lo.mono sub) (hi.mono sub)

#print axioms horizontal_bounded
#print axioms horizontal_interval
end
end Ch6Upper.Plane56.Intervals
