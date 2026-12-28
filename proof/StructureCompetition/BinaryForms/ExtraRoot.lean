module

public import StructureCompetition.BinaryForms.Lift

/-! A zero at the omitted endpoint forces an additional closing sign change in an interpolating presentation. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {P : ℝ[X]} {S : Finset ℝ} {a : ℝ → ℝ} {f : ℝ → ℝ} {s t b : ℝ}

theorem opposite_product {a b x y : ℝ} (h : 0<a*x) (g : 0<b*y) (hn : a*b<0) : x*y<0 := by
  apply neg_of_mul_neg_left _ (mul_pos h g).le
  have ht := mul_neg_of_neg_of_pos hn (sq_pos_of_ne_zero
    (mul_ne_zero (right_ne_zero_of_mul h.ne') (right_ne_zero_of_mul g.ne')))
  linarith only [ht]

theorem zero_between (hf : Continuous f) (h : s<t) (ho : f s*f t<0) :
    ∃ z∈Ioo s t, f z=0 := by
  rcases mul_neg_iff.mp ho with ⟨hs,ht⟩|⟨hs,ht⟩
  · exact intermediate_value_Ioo' h.le hf.continuousOn ⟨ht,hs⟩
  exact intermediate_value_Ioo h.le hf.continuousOn ⟨hs,ht⟩

theorem gap_zero_mass (hf : Continuous f) (hs : ∀ x∈S, x∈Ioo b (b+π))
    (h : ∀ x∈S, 0<a x*f x) (hz : f (b+π)=0) :
    RootMass f ((changes S a).card+1) := by
  obtain ⟨T,_,ht,hu⟩ := gap_picks (G := changes S a) (S := S)
    (p := fun x => f x=0) (Finset.filter_subset _ _) (by
      intro p hp
      obtain ⟨g,he⟩ := change_mem.mp hp
      exact zero_between hf g.lt (opposite_product (h _ g.left) (h _ g.right) he))
  have loc (x) (hx : x∈T) : x∈Ioo b (b+π) := by
    obtain ⟨u,hg,hl⟩ := (hu x hx).2
    have g := (change_mem.mp hg).1
    exact ⟨(hs _ g.left).1.trans hl.1,hl.2.trans (hs _ g.right).2⟩
  have he : b+π∉T := fun e => (loc _ e).2.false
  refine RootMass.of_orders (S := insert (b+π) T) (a := b) (w := fun _ => 1) ?_ ?_ ?_
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact ⟨by linarith only [pi_pos],le_rfl⟩
    exact Ioo_subset_Ioc_self (loc _ hx)
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact ⟨hz,trivial⟩
    exact ⟨(hu x hx).1,trivial⟩
  simp [Finset.card_insert_of_notMem he,ht]

theorem forced_closing (h : 1<S.card) (hs : ∀ x∈S, x∈Ioo b (b+π))
    (hmatch : ∀ x∈S, 0<a x*traceForm d (mixture d S a) x)
    (hz : traceForm d (mixture d S a) (b+π)=0) (hne : S.Nonempty) :
    (-1:ℝ)^d * a (S.min' hne) * a (S.max' hne)<0 := by
  have hn (x) (hx : x∈S) := (hmatch x hx).ne'
  have hm := gap_zero_mass (trace_continuous d _) hs hmatch hz
  have hp : mixture d S a≠0 := by
    obtain ⟨x,hx⟩ := hne
    have he := hn x hx
    intro heq
    simp [heq,traceForm,hom] at he
  have hu := sign_variation h (fun x hx => Ioo_subset_Ioc_self (hs x hx))
    (fun x hx hc => hn x hx (by rw [hc,zero_mul])) hp hm
  by_contra hh
  rw [variations_eq _ _ hne,ite_eq_right hh] at hu
  omega

end
end StructureCompetition.BinaryForms
