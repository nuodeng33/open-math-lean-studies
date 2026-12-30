import BalanceLimit

namespace QuietSlope
open Finset JointSlope
noncomputable section

variable {I : Type*} [Fintype I] {E : I → I → Prop} {w s t m u : I → ℝ}

def semistable (E : I → I → Prop) (m : I → ℝ) :=
  (∑ i, m i) = 0 ∧ ∀ S : Finset I, Upper E S → (∑ i ∈ S, m i) ≤ 0

theorem sink (h : semistable E m) (i : I) (hi : ∀ j, ¬ E i j) :
    m i ≤ 0 := by
  have hs : Upper E {i} := by
    intro k j he hk
    obtain rfl := mem_singleton.mp hk
    exact (hi _ he).elim
  simpa only [sum_singleton] using h.2 _ hs

theorem sourceLe (h : semistable E m) (i : I) (hi : ∀ j, ¬ E j i) :
    0 ≤ m i := by
  classical
  have hs : Upper E ({i} : Finset I)ᶜ := by
    intro k j he _
    exact mem_compl.mpr (fun hh => hi k ((mem_singleton.mp hh) ▸ he))
  have hh := sum_add_sum_compl {i} m
  rw [sum_singleton,h.1] at hh
  linarith [h.2 _ hs]

theorem weakLimit (hm : ∀ c : ℝ, 0<c → semistable E (fun i => m i+c*u i)) :
    semistable E m := by
  have h : ∀ c : ℝ, 0<c → (∑ i, m i)+c*(∑ i, u i) = 0 := by
    intro c hc
    simpa only [sum_add_distrib,← mul_sum] using (hm c hc).1
  refine ⟨by linarith [h 1 (by norm_num),h 2 (by norm_num)],fun S hs => ?_⟩
  apply limitBound (k:=0) (y:=∑ i ∈ S, u i)
  intro c hc
  simpa only [sum_add_distrib,←mul_sum,mul_zero] using (hm c hc).2 S hs

theorem restricted (hm : semistable E m) (hd : twoLayers E)
    (S : Finset I) (hS : ∀ i j, E i j → i ∈ S → j ∉ S → m j = 0) :
    (∑ i ∈ S, m i) ≤ 0 := by
  classical
  let P := univ.filter (fun j => j ∈ S ∨ (∃ i ∈ S, E i j))
  have hs : S ⊆ P := fun i hi => mem_filter.mpr ⟨mem_univ _,Or.inl hi⟩
  have hp : Upper E P := by
    intro i j hij hi
    rcases (mem_filter.mp hi).2 with hh|⟨k,hk,h⟩
    · exact mem_filter.mpr ⟨mem_univ _,Or.inr ⟨i,hh,hij⟩⟩
    · exact (hd k i j h hij).elim
  have he : ∑ i ∈ S, m i = ∑ i ∈ P, m i := by
    apply sum_subset hs
    intro j hj hn
    obtain ⟨i,hi,hij⟩ := (mem_filter.mp hj).2.resolve_left hn
    exact hS _ _ hij hi hn
  exact he.le.trans (hm.2 P hp)

end
end QuietSlope
