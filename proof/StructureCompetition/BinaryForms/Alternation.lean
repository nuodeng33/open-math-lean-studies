module

public import StructureCompetition.BinaryForms.Remaining

/-! The product of sine differences changes sign between adjacent support sites. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {s t b : ℝ} {S : Finset ℝ} {a : ℝ → ℝ}

theorem sin_pos_chart (hs : s∈Ioc b (b+π)) (ht : t∈Ioc b (b+π)) (hl : s<t) :
    0<sin (t-s) :=
  sin_pos_of_pos_of_lt_pi (sub_pos.mpr hl) (by linarith only [hs.1,ht.2])

theorem kernel_deriv_ne (hl : ∀ t∈S, t∈Ioc b (b+π)) (hs : s∈S) :
    deriv (kernelFactor S) s≠0 := by
  rw [kernel_at hs]
  apply Finset.prod_ne_zero_iff.mpr
  intro t ht
  exact sin_ne_of_chart (hl t (Finset.mem_of_mem_erase ht)) (hl s hs) (Finset.mem_erase.mp ht).1

theorem kernel_flip (hl : ∀ t∈S, t∈Ioc b (b+π)) (h : Gap S (s,t)) :
    deriv (kernelFactor S) s*deriv (kernelFactor S) t<0 := by
  have hs : s∈S := h.left
  have ht : t∈S := h.right
  have hst : s<t := h.lt
  have hk : 0<∏ x∈(S.erase s).erase t, (sin (s-x)*sin (t-x)) := by
    refine Finset.prod_pos (fun x hx => ?_)
    obtain ⟨hn,hx⟩ := Finset.mem_erase.mp hx
    obtain ⟨hn',hx⟩ := Finset.mem_erase.mp hx
    rcases lt_or_gt_of_ne hn' with hxy|hxy
    · exact mul_pos (sin_pos_chart (hl _ hx) (hl _ hs) hxy)
        (sin_pos_chart (hl _ hx) (hl _ ht) (hxy.trans hst))
    have hh : t<x := lt_of_le_of_ne (h.next x hx hxy) hn.symm
    rw [←neg_sub x s,←neg_sub x t,sin_neg,sin_neg,neg_mul_neg]
    exact mul_pos (sin_pos_chart (hl _ hs) (hl _ hx) hxy)
      (sin_pos_chart (hl _ ht) (hl _ hx) hh)
  rw [Finset.prod_mul_distrib] at hk
  rw [kernel_at hs,kernel_at ht,
    ←Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hst.ne.symm,ht⟩ : t∈S.erase s),
    ←Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hst.ne,hs⟩ : s∈S.erase t),
    Finset.erase_right_comm (s := S) (a := t),mul_mul_mul_comm,←neg_sub t s,sin_neg]
  have hp := sin_pos_chart (hl _ hs) (hl _ ht) hst
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hp) hp) hk

theorem uniform_sign (hs : S.Nonempty) (ha : ∀ x∈S, a x≠0)
    (hg : ∀ u, Gap S u → 0<a u.1*a u.2) :
    ∃ c : ℝ, ∀ t∈S, 0<c*a t := by
  let f := fun x => if 0<a x then (1:ℝ) else -1
  have hf : ∀ u, Gap S u → f u.1=f u.2 := by
    intro u h
    rcases mul_pos_iff.mp (hg u h) with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · simp [f,h₁,h₂]
    simp [f,h₁.not_gt,h₂.not_gt]
  obtain ⟨s,h⟩ := hs
  refine ⟨f s,fun t ht => ?_⟩
  rw [constant_adjacent S hf s h t ht]
  unfold f
  split
  · rwa [one_mul]
  rename_i he
  rw [neg_one_mul,neg_pos]
  exact lt_of_le_of_ne (not_lt.mp he) (ha _ ht)

end
end StructureCompetition.BinaryForms
