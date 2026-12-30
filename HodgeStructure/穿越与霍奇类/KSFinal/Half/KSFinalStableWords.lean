import KSFinalHalfTable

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

include hf hd hn

/-- A five-letter and a four-letter word avoiding both mixed axes
    give a common witness throughout a rational family. -/
theorem stable_pair (j : I) (r t : Finset I) (hr : r.card=5) (ht : t.card=4)
    (hj : j ∈ rᶜ) (hdis : Disjoint rᶜ t) :
    (eraseAxis F j).proj (tr K N) (F.word r).val = 0 ∧
    (eraseAxis F j).proj (tr K N) ((F.word t).val*(F.word r).val) =
      (F.word t).val*(F.word r).val ∧
    ∀ A ∈ F.zeroReads C hc j,
      A ((F.word t).val*(F.word r).val) = (F.word t).val*A (F.word r).val := by
  let J := adjoint C hc
  have hs : (rᶜ : Finset I).card = 4 := by rw [Finset.card_compl,hd,hr]
  let s := rᶜ
  have hs : s.card = 4 := hs
  let x := (F.word r).val
  let u := (F.word t).val
  have hx : F.signs s x := by
    intro i
    simpa only [label,hr,show 5 % 2 ≠ 0 by decide,ite_false] using F.word_sign i r
  have hu : F.signs t u := by
    intro i
    simpa only [label,ht,show 4 % 2 = 0 by decide,ite_true] using F.word_sign i t
  have hx' : J.ρ x = x := by unfold x;rw [F.reverse_word J hf,hr];norm_num [revSign]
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
  refine ⟨?_,?_,fun _ h =>
    (F.zero_blind C hc hf hd hn j u hmark hcent hu' h x comm hanti).2.2⟩
  · simpa only [hs,show (4:ℕ) ≠ 8 by decide,false_and,ite_false] using h1
  · rw [ite_eq_left (show (s ∪ t).card = 8 ∧ j ∈ s ∪ t from
        ⟨by rw [Finset.card_union_of_disjoint hdis,hs,ht],Finset.mem_union_left _ hj⟩)] at h2
    exact h2


omit hf hd hn [Invertible (2:K)] [CharZero K] [DecidableEq I] [Fintype I] in
theorem letters_equal (G : Family K I (Square K N)) (l : List I)
    (h : ∀ i ∈ l, F.E i = G.E i) : (F.letters l).val = (G.letters l).val := by
  induction l with
  | nil => simp only [letters_nil]
  | cons a l ih =>
    rw [F.letters_cons,G.letters_cons,h _ List.mem_cons_self,ih]
    exact fun i hi => h _ (List.mem_cons_of_mem _ hi)

end Family

end
end KSFinal
