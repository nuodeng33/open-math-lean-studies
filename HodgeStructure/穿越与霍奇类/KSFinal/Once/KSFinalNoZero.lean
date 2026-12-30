import KSFinalLanguage

namespace KSFinal
noncomputable section

variable {K A I : Type*} [Field K] [Ring A] [Algebra K A]

open Forms
namespace Family
variable {N : Type*} [DecidableEq I] [Fintype I] [Fintype N] [DecidableEq N]
    [Invertible (2:K)] [CharZero K]
    (F : Family K I (Square K N)) (C : (Square K N)ˣ) (hc : C.val.transpose = -C.val)
    (hf : ∀ i, (adjoint C hc).ρ (F.E i) = F.E i)
    (hd : Fintype.card I = 9) (hn : Fintype.card N = 32)



omit [Fintype I] [DecidableEq I] [Invertible (2:K)] [CharZero K] in
theorem commute_sublist (x : Square K N) (l : List I)
    (h : ∀ i ∈ l, F.E i * x = x * F.E i) :
    (F.letters l).val * x = x * (F.letters l).val := by
  induction l with
  | nil => simp [letters_nil]
  | cons a l ih =>
    rw [letters_cons,mul_assoc,ih (fun i hi => h _ (List.mem_cons_of_mem _ hi)),← mul_assoc,
      h _ List.mem_cons_self,mul_assoc]

omit [Invertible (2:K)] [CharZero K] [Fintype I] in
theorem signs_union (s t : Finset I) (h : Disjoint s t) (x y : Square K N)
    (hx : F.signs s x) (hy : F.signs t y) : F.signs (s ∪ t) (y*x) := by
  intro i
  rw [F.τ_mul,hx,hy]
  by_cases hs : i ∈ s
  · have ht := Finset.disjoint_left.mp h hs
    simp [hs,ht]
  · by_cases ht : i ∈ t <;> simp [hs,ht]

include hd in
omit [Invertible (2:K)] [CharZero K] in
theorem four_pair (j : I) :
    ∃ s t : Finset I, s.card = 4 ∧ t.card = 4 ∧ j ∈ s ∧ Disjoint s t := by
  obtain ⟨s,hs,hj⟩ := choose_mode j hd 4 true (by unfold present;decide +kernel)
  have h : 4 ≤ (sᶜ : Finset I).card := by rw [Finset.card_compl,hs,hd];decide
  obtain ⟨t,ht,ht'⟩ := Finset.exists_subset_card_eq h
  exact ⟨s,t,hs,ht',of_decide_eq_true hj,
    Finset.disjoint_left.mpr fun i hi hi' => (Finset.mem_compl.mp (ht hi')) hi⟩

include hf hd hn

theorem opposed (j : I) :
    ∃ s t : Finset I, s.card = 4 ∧ t.card = 4 ∧ j ∈ s ∧ Disjoint s t ∧
      (eraseAxis F j).proj (tr K N) (F.word s).val = 0 ∧
      (eraseAxis F j).proj (tr K N) ((F.word t).val*(F.word s).val) =
        (F.word t).val*(F.word s).val ∧
      ∀ A ∈ F.zeroReads C hc j,
        A ((F.word t).val*(F.word s).val) = (F.word t).val*A (F.word s).val := by
  let J := adjoint C hc
  obtain ⟨s,t,hs,ht,hj,hdis⟩ := four_pair hd j
  let x := (F.word s).val
  let u := (F.word t).val
  have hx : F.signs s x := by
    intro i
    simpa only [label,hs,show 4 % 2 = 0 by decide,ite_true] using F.word_sign i s
  have hu : F.signs t u := by
    intro i
    simpa only [label,ht,show 4 % 2 = 0 by decide,ite_true] using F.word_sign i t
  have hx' : J.ρ x = x := by unfold x;rw [F.reverse_word J hf,hs];norm_num [revSign]
  have hu' : J.ρ u = u := by unfold u;rw [F.reverse_word J hf,ht];norm_num [revSign]
  have comm : u*x = x*u := by
    apply F.commute_sublist
    intro i hi
    have hn : i ∉ s := fun e => (Finset.disjoint_left.mp hdis e) (Finset.mem_toList.mp hi)
    exact (F.τ_fixed _ _).mp ((hx i).trans (ite_eq_right hn))
  have hanti : F.E j*x = -(x*F.E j) := by rw [← F.shift,hx,ite_eq_left hj,neg_mul]
  have hmark : u*F.E j = F.E j*u :=
    ((F.τ_fixed _ _).mp ((hu j).trans (ite_eq_right (Finset.disjoint_left.mp hdis hj)))).symm
  have hcent (z) (hz : z ∈ F.Z) : u*z=z*u :=
    F.commute_letters _ (fun i => (F.τ_fixed _ _).mp ((F.mem_Z _).mp hz i)) _
  have hp := fun i => (adjoint_fixed C hc _).mp (hf i)
  have hy : J.ρ (u*x) = u*x := by rw [J.reverse,hu',hx',comm]
  have h1 := target_value F C hc hp hn hd j s x hx hx'
  have h2 := target_value F C hc hp hn hd j _ _
    (F.signs_union s t hdis x u hx hu) hy
  refine ⟨s,t,hs,ht,hj,hdis,?_,?_,fun _ h =>
    (F.zero_blind C hc hf hd hn j u hmark hcent hu' h x comm hanti).2.2⟩
  · simpa only [hs,show (4:ℕ) ≠ 8 by decide,false_and,ite_false] using h1
  · rw [ite_eq_left (show (s ∪ t).card = 8 ∧ j ∈ s ∪ t from
        ⟨by rw [Finset.card_union_of_disjoint hdis,hs,ht],Finset.mem_union_left _ hj⟩)] at h2
    exact h2

/-- No composition of the stated coefficient operations without a
    four-form contraction can equal the eight-axis target. -/
theorem not_zero_reads (j : I) :
    (eraseAxis F j).proj (tr K N) ∉ F.zeroReads C hc j := by
  obtain ⟨s,t,_,_,_,_,h1,h2,h3⟩ := F.opposed C hc hf hd hn j
  intro h
  have hl := h3 _ h
  rw [h1,h2,mul_zero] at hl
  have : Nonempty N := Fintype.card_pos_iff.mp (by omega)
  exact ((F.word t).isUnit.mul (F.word s).isUnit).ne_zero hl

end Family

end
end KSFinal
