import BalanceSigns

namespace JointSlope
open Finset
noncomputable section

variable {I : Type*} [Fintype I] {E : I → I → Prop} {w s t m u : I → ℝ}
variable {T : Type*} {a b : T → I}

variable [Fintype T] [DecidableEq I]

theorem represent (hp : bipolar (arc a b) s) :
    (stable (arc a b) (fun i => w i*s i) ∧ (∑ i, w i = 1)) ↔
    connects (arc a b) ∧ ∃ r : T → ℝ,
      (∀ e, 0 < r e) ∧ (∑ e, r e = 1) ∧ allocation s a b r = w := by
  constructor
  · rintro ⟨hm,hw⟩
    exact ⟨join hm,allEdges hp hw hm⟩
  · rintro ⟨hc,r,hr,he,rfl⟩
    exact ⟨positive hp hc hr,mass hp he⟩

variable [Nontrivial I] {P : Type*}
omit [DecidableEq I] in
theorem joint (hd : twoLayers (arc a b)) (u : P → I → ℝ) (x : P → ℝ) :
    (∃ w : I → ℝ, (∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧
      stable (arc a b) (fun i => w i*s i) ∧
      ∀ p, (∑ i, w i * u p i) = x p) ↔
    bipolar (arc a b) s ∧ connects (arc a b) ∧
    ∃ r : T → ℝ, (∀ e, 0 < r e) ∧ (∑ e, r e = 1) ∧
      ∀ p, (∑ e, r e * bond s (u p) (a e) (b e)) = x p := by
  classical
  constructor
  · rintro ⟨w,hw,h1,hm,h⟩
    have hp := signs hd hw hm
    obtain ⟨hc,r,hr,he,ha⟩ := (represent hp).mp ⟨hm,h1⟩
    refine ⟨hp,hc,r,hr,he,fun p => ?_⟩
    rw [← average,ha,h]
  · rintro ⟨hp,hc,r,hr,he,h⟩
    have hm := positive hp hc hr
    exact ⟨_,forceMass hm hp,mass hp he,hm,fun p => by rw [average,h]⟩

omit [Fintype T] [DecidableEq I] in
theorem exclude (hd : twoLayers E) (hw : ∀ i, 0 < w i)
    (h1 : ∑ i, w i = 1) {c : ℝ} (hc : 0 < c)
    (hb : twoRow E s t c)
    (ht : 1+c/2 ≤ ∑ i, w i * (s i*t i))
    {i j : I} (hij : E i j) (hg : t i-t j ≠ 2) :
    ¬stable E (fun i => w i*s i) :=
  fun hm => hg (saturate (signs hd hw hm) h1 hm hc hb ht i j hij).1

omit [Fintype T] [DecidableEq I] [Nontrivial I] in
theorem moment (w t u : I → ℝ) (c : ℝ)
    (h₁ : (∑ i, w i*(t i*t i)) = 1)
    (h₂ : (∑ i, w i*(u i*t i)) = 1/2) :
    (∑ i, w i*((t i+c*u i)*t i)) = 1+c/2 := by
  calc
    _ = ∑ i, (w i*(t i*t i)+c*(w i*(u i*t i))) := by apply sum_congr rfl; intros; ring
    _ = _ := by rw [sum_add_distrib,←mul_sum,h₁,h₂]; ring

end
end JointSlope
