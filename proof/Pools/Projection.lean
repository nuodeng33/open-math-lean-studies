module

public import Pools.Sequential

@[expose] public section
namespace MultiplicationBudget.Pools
open Packing Finset
open scoped BigOperators
noncomputable section

variable {J I A Ω T : Type} [DecidableEq J] [Fintype I] [DecidableEq I]
  [Fintype A] [Nonempty A] [Fintype Ω] [Fintype T]
  {e : I → J} {S : Finset J} {π : T → Ω} {q : T → J → A} {b : ℝ}

omit [DecidableEq I] [Fintype A] [Nonempty A] in
lemma event (inj : Function.Injective e) (g : I → A) (x y : J → A) :
    Matches (univ.image e) x (Function.extend e g y) ↔ x ∘ e = g := by
  constructor
  · intro h
    funext i
    exact (h _ (mem_image_of_mem e (mem_univ i))).trans (inj.extend_apply _ _ i)
  intro eq j hj
  obtain ⟨i,_,rfl⟩ := mem_image.mp hj
  rw [inj.extend_apply]
  exact congrFun eq i

omit [DecidableEq I] in
open Classical in
theorem Controlled.entry (ctl : Controlled S π q b) (inj : Function.Injective e)
    (sub : ∀ i, e i ∈ S) (g : I → A) (w : Ω → ℝ) (pos : ∀ x, 0 ≤ w x) :
    (𝔼 t, if q t ∘ e = g then w (π t) else 0) ≤
      factor A b ^ Fintype.card I * 𝔼 x, w x := by
  have inc : univ.image e ⊆ S := by
    intro j hj
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    exact sub i
  let y : J → A := fun _ => Classical.choice inferInstance
  have h := ctl _ inc (Function.extend e g y) w pos
  rw [card_image_of_injective _ inj,card_univ] at h
  apply le_trans _ h
  apply avg_mono
  intro t
  by_cases eq : q t ∘ e = g
  · rw [ite_eq_left eq,cylinder,ite_eq_left ((event inj g (q t) y).mpr eq)]
  rw [ite_eq_right eq]
  exact cylinder_pos _ _ _ (pos _)

theorem Controlled.project (ctl : Controlled S π q b) (inj : Function.Injective e)
    (sub : ∀ i, e i ∈ S) (F : Ω → (I → A) → ℝ) (pos : ∀ x g, 0 ≤ F x g) :
    (𝔼 t, F (π t) (q t ∘ e)) ≤ b^Fintype.card I * 𝔼 g, 𝔼 x, F x g := by
  classical
  have split (t : T) :
      F (π t) (q t ∘ e) = ∑ g : I → A, if q t ∘ e = g then F (π t) g else 0 := by
    rw [Finset.sum_ite_eq,ite_eq_left (mem_univ _)]
  have cmp := Finset.sum_le_sum (s := univ) (fun g _ =>
    ctl.entry inj sub g (fun x => F x g) (fun x => pos x g))
  rw [←Finset.expect_sum_comm,←Finset.mul_sum] at cmp
  simp_rw [split]
  apply cmp.trans_eq
  rw [factor,div_pow,Fintype.expect_eq_sum_div_card (fun g => 𝔼 x, F x g),Fintype.card_fun,
    Nat.cast_pow]
  ring

end
end MultiplicationBudget.Pools
