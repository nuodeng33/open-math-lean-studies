module

public import StructureCompetition.BinaryForms.Difference

/-! Two balanced forms agreeing in signed weight at one supported site must coincide when at least three lines are used. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {P Q R : ℝ[X]} {S T U : Finset ℝ} {a w v : ℝ → ℝ} {b : ℝ}

theorem difference_size (h : R=mixture d U a) (hn : R≠0) (hc : 3≤S.card)
    (hl : ∀ x∈S, x∈Ioc b (b+π))
    (hz : ∀ x∈S, traceForm d R x≠0 → x∈U) : 1<U.card := by
  by_contra! hu
  have hne : U.Nonempty := by
    by_contra! em
    exact hn (h.trans (by simp [em,mixture]))
  obtain ⟨x,rfl⟩ := Finset.card_eq_one.mp (le_antisymm hu (Finset.card_pos.mpr hne))
  have ha : a x≠0 := by
    intro he
    exact hn (h.trans (by simp [mixture,he]))
  have hs : 1<(S.erase x).card := by
    by_cases hx : x∈S
    · rw [Finset.card_erase_of_mem hx];omega
    rw [Finset.erase_eq_of_notMem hx];omega
  obtain ⟨y,hy,he⟩ := span_plane hs (fun y hy => hl _ (Finset.mem_of_mem_erase hy)) x
  have hr : traceForm d R y≠0 := by
    rw [h,mixture_value,Finset.sum_singleton,cosine_rev y x]
    exact mul_ne_zero ha (pow_ne_zero _ he)
  exact (Finset.mem_erase.mp hy).1 (Finset.mem_singleton.mp (hz y (Finset.mem_of_mem_erase hy) hr))

theorem Lift.rigid (h : Lift d P b S w) (k : Lift d Q b T v) (hc : 3≤S.card)
    (hx : b+π∈S) (hy : b+π∈T) (hs : traceForm d P (b+π)=traceForm d Q (b+π))
    (hw : w (b+π)=v (b+π)) : P=Q := by
  let a := amplitude d P S w-amplitude d Q T v
  let U := (S∪T).filter (fun t => a t≠0)
  have hr : P-Q=mixture d U a := difference_repr h k
  have hp : a (b+π)=0 := by simp only [a,Pi.sub_apply,amplitude,ite_eq_left hx,ite_eq_left hy,
    hs,hw,sub_self]
  have hl (t) (ht : t∈U) : t∈Ioo b (b+π) := by
    obtain ⟨hu,hn⟩ := Finset.mem_filter.mp ht
    have g := (Finset.mem_union.mp hu).elim (h.loc t) (k.loc t)
    exact ⟨g.1,lt_of_le_of_ne g.2 (fun e => hn (e.symm ▸ hp))⟩
  by_contra hn
  have hc' := difference_size hr (sub_ne_zero.mpr hn) hc h.loc (by
    intro t ht he
    have he' := Finset.mem_union_left T ht
    have hv := difference_sign h k he' he
    exact Finset.mem_filter.mpr ⟨he',left_ne_zero_of_mul hv.ne'⟩)
  apply sub_ne_zero.mpr hn
  apply cancelled_power hl hc' (fun _ ht => (Finset.mem_filter.mp ht).2) hr
  · exact fun x ht => difference_sign h k (Finset.mem_filter.mp ht).1
  · exact fun x ht => difference_double h k (Finset.mem_filter.mp ht).1
  exact difference_double h k (Finset.mem_union_left _ hx) (by rw [trace_sub,hs,sub_self])

end
end StructureCompetition.BinaryForms
