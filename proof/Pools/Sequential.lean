module

public import Pools.Transition

@[expose] public section
namespace MultiplicationBudget.Pools
open Packing Finset
open scoped BigOperators
noncomputable section

variable {Ω J A : Type} [Fintype Ω] [Nonempty Ω] [Fintype A] [Nonempty A]
  {valid : Finset J → Ω → (J → A) → Prop} {b : ℝ}

lemma start (b : ℝ) (init : ∀ ω q, valid ∅ ω q) : Sample valid b ∅ := by
  let q : Ω → J → A := fun _ _ => Classical.choice inferInstance
  refine ⟨Ω,inferInstance,inferInstance,id,q,fun _ => init _ _,?_⟩
  intro R sub g w _
  have eq : R = ∅ := Finset.subset_empty.mp sub
  have hit (ω : Ω) : Matches ∅ (q ω) g := by simp [Matches]
  simp only [eq,id_eq,cylinder,hit,ite_true,card_empty,pow_zero,one_mul,le_refl]

variable [DecidableEq J] [DecidableEq A]

omit [Nonempty Ω] in
lemma Sample.next {S : Finset J} (h : Sample valid b S) (hb : 0 ≤ b)
    (j : J) (next : ∀ ω q, valid S ω q → ∃ W : Finset A, Sufficient A W b ∧
        ∀ a ∈ W, valid (insert j S) ω (Function.update q j a)) :
    Sample valid b (insert j S) := by
  classical
  obtain ⟨T,_,_,π,q,data,ctl⟩ := h
  choose W ok accepted using (fun t => next _ _ (data t))
  let _ : ∀ t : T, Nonempty ↥(W t) := fun t => (ok t).nonempty.to_subtype
  let V := T × ((t : T) → W t)
  let out (v : V) := Function.update (q v.1) j (v.2 v.1).val
  refine ⟨V,inferInstance,inferInstance,fun v => π v.1,out,
    fun v => accepted _ _ (v.2 v.1).property,?_⟩
  intro R sub g w pos
  rw [avg_prod]
  have eq (t : T) :
      (𝔼 x : (s : T) → W s, cylinder R (out (t,x)) g (w (π t))) =
       𝔼 a : W t, cylinder R (Function.update (q t) j a.val) g (w (π t)) :=
    coordinate_mean (T := fun s => ↥(W s)) t
      (fun a => cylinder R (Function.update (q t) j a.val) g (w (π t)))
  simp_rw [eq]
  exact mean_step hb ctl W ok sub g w pos

/-- Finite conditional sampling with changing feasible sets. The same
outcomes dominate every sparse test of the proposal array. -/
theorem generate [LinearOrder J] (target : Finset J) (hb : 0 ≤ b)
    (init : ∀ ω q, valid ∅ ω q)
    (next : ∀ j ∈ target, ∀ S ⊆ target, (∀ i ∈ S, i < j) →
      ∀ ω q, valid S ω q → ∃ W : Finset A, Sufficient A W b ∧
        ∀ a ∈ W, valid (insert j S) ω (Function.update q j a)) :
    Sample valid b target := by
  suffices ∀ T ⊆ target, Sample valid b T from this target le_rfl
  intro T
  induction T using Finset.induction_on_max with
  | empty => exact fun _ => start b init
  | @insert j S high ih =>
    intro sub
    have inc : S ⊆ target := (Finset.subset_insert ..).trans sub
    exact (ih inc).next hb j (next _ (sub (Finset.mem_insert_self ..)) S inc high)

end
end MultiplicationBudget.Pools
