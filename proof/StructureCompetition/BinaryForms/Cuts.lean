module

public import StructureCompetition.BinaryForms.Changes

/-! One separating direction in each sign-changing gap, including nonuniform site sets. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {x t b : ℝ} {l : List ℝ} {S : Finset ℝ} {a : ℝ → ℝ}

theorem sineProduct_pos (h : ∀ q∈l, b<q ∧ q<t) (ht : t≤b+π) : 0<sineProduct l t := by
  apply List.prod_pos
  intro v hv
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hv
  exact sin_pos_of_pos_of_lt_pi (sub_pos.mpr (h q hq).2)
    (by linarith only [ht,(h q hq).1])

theorem transfer_sign {r s u v : ℝ} (h : 0<r*s) (g : 0<r*u*v) : 0<u*s*v := by
  apply pos_of_mul_pos_right _ (sq_nonneg r)
  linarith only [mul_pos h g]

theorem internal_cuts (hn : S.Nonempty) (hs : ∀ x∈S, x∈Ioc b (b+π)) (ha : ∀ x∈S, a x≠0) :
    ∃ l : List ℝ, l.length=(changes S a).card ∧
      (∀ q∈l, S.min' hn<q ∧ q<S.max' hn) ∧
      ∀ x∈S, 0<a (S.max' hn)*a x*sineProduct l x := by
  induction S using Finset.induction_on_max with
  | empty => exact (Finset.not_nonempty_empty hn).elim
  | insert t S hl ih =>
    have ht := hs t (Finset.mem_insert_self _ _)
    have nt := ha t (Finset.mem_insert_self _ _)
    by_cases h : S.Nonempty
    · obtain ⟨l,hc,hi,hv⟩ := ih h (fun x hx => hs x (Finset.mem_insert_of_mem hx))
        (fun x hx => ha x (Finset.mem_insert_of_mem hx))
      let y := S.max' h
      let z := S.min' h
      have hy : y∈S := S.max'_mem h
      have hz : z∈S := S.min'_mem h
      have hz' : b<z := (hs _ (Finset.mem_insert_of_mem hz)).1
      have hy' : y<t := hl _ hy
      have zy : z≤y := S.min'_le _ hy
      have hy0 := ha y (Finset.mem_insert_of_mem hy)
      have hi' (q) (hq : q∈l) : z<q ∧ q<t := ⟨(hi _ hq).1,(hi _ hq).2.trans hy'⟩
      have ht' := sineProduct_pos (fun q hq => ⟨hz'.trans (hi' _ hq).1,(hi' _ hq).2⟩) ht.2
      rw [change_last h hl,Finset.max'_insert _ _ h,Finset.min'_insert _ _ h,
        max_eq_left hy'.le,min_eq_right (hl _ hz).le]
      by_cases hneg : a y*a t<0
      · rw [ite_eq_left hneg]
        obtain ⟨q,hq,hq'⟩ := exists_between hy'
        refine ⟨q::l,by rw [List.length_cons,hc],?_,?_⟩
        · intro v hh
          rcases List.mem_cons.mp hh with rfl|hv'
          · exact ⟨zy.trans_lt hq,hq'⟩
          exact hi' _ hv'
        intro x hx
        rw [sineProduct_cons]
        rcases Finset.mem_insert.mp hx with rfl|hx
        · have hp := sin_pos_of_pos_of_lt_pi (sub_pos.mpr hq')
            (by linarith only [ht.2,hz',zy,hq])
          exact mul_pos (mul_self_pos.mpr nt) (mul_pos hp ht')
        have hx' : x<q := (S.le_max' _ hx).trans_lt hq
        have hxx := (hs _ (Finset.mem_insert_of_mem hx)).1
        have hn := sin_neg_of_neg_of_neg_pi_lt (sub_neg.mpr hx')
          (by linarith only [ht.2,hq',hxx])
        have hh := transfer_sign (r := a y) (s := a x*sineProduct l x)
          (by rw [←mul_assoc]; exact hv x hx) (mul_pos_of_neg_of_neg hneg hn)
        linarith only [hh]
      rw [ite_eq_right hneg,Nat.add_zero]
      refine ⟨l,hc,hi',?_⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact mul_pos (mul_self_pos.mpr nt) ht'
      have hh := transfer_sign (r := a y) (s := a x*sineProduct l x)
        (by rw [←mul_assoc];exact hv x hx)
        (show 0<a y*a t*1 by
          rw [mul_one]
          exact lt_of_le_of_ne (not_lt.mp hneg) (mul_ne_zero hy0 nt).symm)
      linarith only [hh]
    have em := Finset.not_nonempty_iff_eq_empty.mp h
    subst S
    have hc := change_card ({t} : Finset ℝ) a
    simp only [Finset.card_singleton,Nat.sub_self,Nat.le_zero] at hc
    refine ⟨[],hc.symm,by simp,?_⟩
    simpa [sineProduct] using mul_self_pos.mpr nt

end
end StructureCompetition.BinaryForms
