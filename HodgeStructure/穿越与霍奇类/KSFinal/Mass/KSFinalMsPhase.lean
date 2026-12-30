import KSFinalMsSuccessor

namespace KSFinal
noncomputable section
namespace Mass


open Standard
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}

omit [DecidableEq I] in
theorem first_source (u : I→ℚ) (x : Tensors I (n+2)) (t : Index I n)
    (h : first u x t≠0) :
    ∃ i, x (prep i (prep i t)) ≠ 0 := by
  by_contra hn
  apply h
  apply Finset.sum_eq_zero
  intro i _
  rw [show x (prep i (prep i t))=0 from Classical.byContradiction (fun he => hn ⟨i,he⟩),
    mul_zero]

omit [Fintype I] in
theorem relabel_balanced (m : ℕ) (x : Tensors I n) (hb : balanced m x)
    (π : Equiv.Perm (Fin n)) : balanced m (relabel π x) := by
  intro t ht i
  have he := hb (t ∘ π) ht i
  rwa [occ_relabel] at he

theorem early (u : I→ℚ) (x : Tensors I (n+2)) (hb : balanced 1 x) :
    balanced 1 (first u x) := by
  intro t ht j
  obtain ⟨i,hi⟩ := first_source u x t ht
  have he := hb _ hi j
  rw [occ_prep,occ_prep] at he
  split at he <;> omega

theorem complete_block (m : ℕ) (x : Tensors I n) (hb : balanced m x)
    (hn : n=Fintype.card I*m) (t : Index I n) (ht : x t≠0) (i : I) :
    occurrences t i=m := by
  have hc := count_low m 0 (by omega : n=Fintype.card I*m+2*0) t (hb _ ht)
  have hu : (Finset.univ.filter fun j => occurrences t j=m)=Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ,hc,Nat.sub_zero]
  have hi : i∈(Finset.univ.filter fun j => occurrences t j=m) := by rw [hu];simp
  exact (Finset.mem_filter.mp hi).2

theorem wrap (u : I→ℚ) (x : Tensors I (n+2)) (m : ℕ) (hb : balanced m x)
    (hn : n+2=Fintype.card I*m) (hm : 1<m) :
    balanced (m-2) (first u x) := by
  intro t ht j
  obtain ⟨i,hi⟩ := first_source u x t ht
  have he := complete_block m x hb hn _ hi j
  rw [occ_prep,occ_prep] at he
  split at he <;> omega

def nextLevel (m l : ℕ) := if l=0 then m-2 else m

def nextCount (d l : ℕ) := if l=0 then d-1 else l-1

theorem next_parameters (d m l : ℕ) (ho : m%2=1) (hl : l<d)
    (hn : n+2=d*m+2*l) (hd : d<n+2) :
    nextLevel m l % 2=1 ∧ nextCount d l<d ∧
      n=d*nextLevel m l+2*nextCount d l := by
  rw [nextLevel,nextCount]
  by_cases h : l=0
  · rw [ite_eq_left h,ite_eq_left h]
    have hm : 1<m := by
      by_contra hh
      have : m=1 := by omega
      simp [this,h] at hn
      omega
    have he : d*m=d*(m-2)+2*d := by
      conv_lhs => rhs;rw [show m=m-2+2 by omega]
      rw [Nat.mul_add,Nat.mul_comm d 2]
    omega
  rw [ite_eq_right h,ite_eq_right h]
  omega

theorem balanced_law (u : I→ℚ) (hu : ∀ i, u i*u i=1) (k : I)
    (x : Tensors I (n+2)) (hx : x≠0) (m l : ℕ)
    (hn : n+2=Fintype.card I*m+2*l) (hd : Fintype.card I<n+2)
    (hb : balanced m x) (hm : m%2=1) (hl : l<Fintype.card I) :
    (∃ π : Equiv.Perm (Fin (n+2)), first u (relabel π x)≠0 ∧
      ¬balanced (nextLevel m l) (first u (relabel π x))) ↔ 1<m ∧ 0<l := by
  rw [nextLevel]
  by_cases h : l=0
  · have hm' : 1<m := by
      by_contra hh
      have : m=1 := by omega
      simp [this,h] at hn
      omega
    rw [ite_eq_left h]
    refine iff_of_false ?_ (by omega)
    rintro ⟨π,_,he⟩
    exact he (wrap u _ m (relabel_balanced m x hb π) (by omega) hm')
  rw [ite_eq_right h]
  by_cases g : 1<m
  · exact iff_of_true (branch_exists u hu k x hx m l hn hb g hl) ⟨g,by omega⟩
  have he : m=1 := by omega
  subst m
  refine iff_of_false ?_ (by omega)
  rintro ⟨π,_,hh⟩
  exact hh (early u _ (relabel_balanced _ _ hb π))

end Mass
end
end KSFinal
