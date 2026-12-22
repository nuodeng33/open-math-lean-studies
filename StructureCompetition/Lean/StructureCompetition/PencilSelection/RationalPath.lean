module

public import StructureCompetition.PencilSelection.MarkedComparison

/-!
# Rational functions along a parameter segment

PAIR-OBSTRUCTION.md §6. Require the denominator to be nonzero
at the certified endpoint. It may vanish at the other end. A
nonzero certified value excludes zeros near that end away from
the endpoint itself.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def RationalAtOne (f : ℝ → ℝ) : Prop :=
  ∃ p q : ℝ[X], q.eval 1 ≠ 0 ∧ ∀ t, q.eval t ≠ 0 → f t = p.eval t/q.eval t

variable {f g : ℝ → ℝ}

theorem rat_const (c : ℝ) : RationalAtOne (fun _ => c) :=
  ⟨C c,1,by simp,by simp⟩

theorem rat_id : RationalAtOne (fun t => t) :=
  ⟨X,1,by simp,by simp⟩

theorem RationalAtOne.congr (hf : RationalAtOne f) (he : ∀ x, f x = g x) :
    RationalAtOne g := funext he ▸ hf

theorem RationalAtOne.add (hf : RationalAtOne f) (hg : RationalAtOne g) :
    RationalAtOne (fun t => f t + g t) := by
  obtain ⟨p,q,hq,he⟩ := hf
  obtain ⟨r,s,hs,hh⟩ := hg
  refine ⟨p*s+r*q,q*s,by rw [eval_mul]; exact mul_ne_zero hq hs,?_⟩
  intro t ht
  dsimp only
  rw [eval_mul] at ht
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp ht
  rw [he t ha,hh t hb,eval_add,eval_mul,eval_mul,eval_mul]
  field_simp

theorem RationalAtOne.mul (hf : RationalAtOne f) (hg : RationalAtOne g) :
    RationalAtOne (fun t => f t * g t) := by
  obtain ⟨p,q,hq,he⟩ := hf
  obtain ⟨r,s,hs,hh⟩ := hg
  refine ⟨p*r,q*s,by rw [eval_mul]; exact mul_ne_zero hq hs,?_⟩
  intro t ht
  dsimp only
  rw [eval_mul] at ht
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp ht
  rw [he t ha,hh t hb,eval_mul,eval_mul,div_mul_div_comm]

theorem RationalAtOne.inv (hf : RationalAtOne f) (hn : f 1 ≠ 0) :
    RationalAtOne (fun t => (f t)⁻¹) := by
  obtain ⟨p,q,hq,he⟩ := hf
  have hp : p.eval 1 ≠ 0 := fun h => hn (by rw [he _ hq,h,zero_div])
  refine ⟨q*q,p*q,by rw [eval_mul]; exact mul_ne_zero hp hq,?_⟩
  intro t ht
  dsimp only
  rw [eval_mul] at ht
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp ht
  rw [he _ hb,eval_mul,eval_mul,inv_div,mul_div_mul_right _ _ hb]

theorem rat_sum {ι : Type*} (s : Finset ι) {z : ι → ℝ → ℝ}
    (h : ∀ i ∈ s, RationalAtOne (z i)) : RationalAtOne (fun t => ∑ i ∈ s, z i t) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact rat_const _
  | @insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h
    simp only [Finset.sum_insert hi]
    exact h.1.add (ih h.2)

theorem eventually_nonzero_poly {p : ℝ[X]} (hp : p.eval 1 ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), p.eval t ≠ 0 := by
  have hn : p ≠ 0 := fun h => hp (by rw [h,eval_zero])
  have hs := finite_setOfPred_isRoot hn
  have h : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ a ∈ {u | p.IsRoot u}, t ≠ a := by
    apply hs.eventually_all.mpr
    intro a _
    by_cases ha : 0 = a
    · subst a
      exact (show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin).mono
        (fun _ ht => ht.ne')
    exact eventually_ne_nhdsWithin ha
  exact h.mono (fun t ht he => ht t he rfl)

theorem RationalAtOne.nonzero (hf : RationalAtOne f) (hn : f 1 ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ≠ 0 := by
  obtain ⟨p,q,hq,he⟩ := hf
  have hp : p.eval 1 ≠ 0 := fun h => hn (by rw [he _ hq,h,zero_div])
  filter_upwards [eventually_nonzero_poly hp,eventually_nonzero_poly hq] with t ht hu
  exact (he t hu).trans_ne (div_ne_zero ht hu)

end
end StructureCompetition.PencilSelection
