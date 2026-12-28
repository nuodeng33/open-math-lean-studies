module

public import PairLaurent.Jet

/-! PAIR-CHARTS. A unique degree-twelve expansion for the monic square root of a degree-twenty-four input. -/
@[expose] public section
namespace MultiplicationBudget.PairLaurent
open Filter Topology Set Polynomial
noncomputable section

open MeanPair

variable {u v : PS} {m n : ℕ} {G D P : ℝ[X]}

lemma center_of_head (h : Centered n P) (hn : 0 < n) : Center (reverseAt n P) := by
  refine ⟨reverse_top ⟨h.degree.le,h.coeff⟩,?_⟩
  exact (reverse_coeff hn _).trans h.center

def Root24 (P : ℝ[X]) (u : PS) : Prop :=
  PowerSeries.constantCoeff u = 1 ∧ u^2 = reverseAt 24 P

open PowerSeries in
theorem exists_root24 (h : Centered 24 P) : ∃! u : PS, Root24 P u := by
  have ht : Top 24 P := ⟨h.degree.le,h.coeff⟩
  let p := reverseAt 24 P - 1
  have hz : PowerSeries.constantCoeff p = 0 := by
    rw [show p = reverseAt 24 P - 1 from rfl,map_sub,map_one,reverse_top ht,sub_self]
  have ha := HasSubst.of_constantCoeff_zero' hz
  let g : PS →ₐ[ℝ] PS := substAlgHom ha
  let t := binomialSeries ℝ (1/2 : ℝ)
  have hx : g PowerSeries.X = p := by
    unfold g
    rw [coe_substAlgHom]
    exact subst_X (R := ℝ) ha
  have he : (g t)^2 = reverseAt 24 P := by
    rw [← map_pow,show t^2 = 1+PowerSeries.X from binomial_square,map_add,map_one,hx]
    unfold p
    ring
  have hs := congrArg PowerSeries.constantCoeff he
  rw [map_pow,reverse_top ht] at hs
  have hh : ∃ u, Root24 P u := by
    rcases sq_eq_one_iff.mp hs with e|e
    · exact ⟨g t,e,he⟩
    exact ⟨-(g t),by rw [map_neg,e,neg_neg],by rw [neg_sq,he]⟩
  obtain ⟨u,hu⟩ := hh
  refine ⟨u,hu,?_⟩
  intro v hv
  have he' : (v+u)*(v-u)=0 := by rw [←sq_sub_sq,hv.2,hu.2,sub_self]
  rcases mul_eq_zero.mp he' with he'|he'
  · have hz' := congrArg PowerSeries.constantCoeff he'
    rw [map_add,hv.1,hu.1,map_zero] at hz'
    norm_num at hz'
  exact sub_eq_zero.mp he'

lemma Root24.center (h : Root24 P u) (hp : Centered 24 P) : Center u := by
  have he := next_row h.1 h.1
  rw [←sq,h.2,(center_of_head hp (by decide)).next] at he
  exact ⟨h.1,by linarith only [he]⟩

lemma Root24.drops (h : Root24 P u) (hp : Centered 24 P) :
    atRow 2 u = atRow 2 (reverseAt 24 P)/2 ∧
    atRow 3 u = atRow 3 (reverseAt 24 P)/2 ∧
    logFive u = logFive (reverseAt 24 P)/2 := by
  obtain ⟨ha,hb,hc⟩ := (h.center hp).drops (h.center hp)
  rw [←sq,h.2] at ha hb hc
  exact ⟨by linarith only [ha],by linarith only [hb],by linarith only [hc]⟩

end
end MultiplicationBudget.PairLaurent
