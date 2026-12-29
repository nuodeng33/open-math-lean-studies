import EndsMass

open Finset
noncomputable section
namespace EndCosts
open scoped Classical
variable {ι α : Type*} [Fintype α]

def Across (S : Finset (Row ι)) (J : Finset ι) : Prop :=
  ∀ x ∈ S, ∀ i ∈ J, ∃ y ∈ S, off i x y ∧ y i ≠ x i

theorem across {v : α → Row ι} (h : Hidden v) (J : Finset ι) : Across (live v) J := by
  intro x hx i _
  by_contra he
  have hone : (live v).filter (off i x) = {x} := by
    ext y
    rw [mem_filter,mem_singleton]
    refine ⟨fun ⟨hy,ht⟩ => ?_,fun q => q.symm ▸ ⟨hx,fun _ _ => rfl⟩⟩
    funext j
    by_cases hj : j = i
    · subst j
      exact by_contra fun hn => he ⟨y,hy,ht,hn⟩
    exact (ht _ hj).symm
  have hm := marginal h i x
  rw [hone,sum_singleton] at hm
  exact (live_iff v x).mp hx hm

def values (S : Finset (Row ι)) (i : ι) := S.image (fun x => x i)

theorem two_values {J : Finset ι} {S : Finset (Row ι)} {i : ι}
    (hS : S.Nonempty) (h : Across S (insert i J)) :
    2 ≤ #(values S i) := by
  obtain ⟨x,hx⟩ := hS
  obtain ⟨y,hy,_,hn⟩ := h x hx i (by simp)
  exact one_lt_card.mpr ⟨y i,mem_image_of_mem _ hy,x i,mem_image_of_mem _ hx,hn⟩

theorem slice {i : ι} {J : Finset ι} {S : Finset (Row ι)}
    (hi : i ∉ J) (h : Across S (insert i J)) (u : ℤ) :
    Across (S.filter (fun x => x i = u)) J := by
  intro x hx j hj
  obtain ⟨hs,hx⟩ := mem_filter.mp hx
  obtain ⟨y,hy,hq,hz⟩ := h x hs j (mem_insert_of_mem hj)
  have hij : i ≠ j := fun e => hi (e.symm ▸ hj)
  exact ⟨y,mem_filter.mpr ⟨hy,(hq i hij).symm.trans hx⟩,hq,hz⟩

theorem count_slices (S : Finset (Row ι)) (i : ι) (m : ℕ)
    (bound : ∀ u ∈ values S i, m ≤ #(S.filter (fun x => x i = u))) :
    #(values S i) * m ≤ #S := by
  have h : Set.MapsTo (fun x : Row ι => x i) (S : Set (Row ι)) (values S i : Set ℤ) :=
    fun _ hx => mem_image_of_mem _ hx
  have hs := Finset.sum_le_sum bound
  simp only [sum_const, nsmul_eq_mul,Nat.cast_id] at hs
  exact hs.trans_eq (card_eq_sum_card_fiberwise h).symm

theorem many {S : Finset (Row ι)} {J : Finset ι}
    (hS : S.Nonempty) (h : Across S J) : 2^#J ≤ #S := by
  induction J using Finset.induction_on generalizing S with
  | empty => simpa using card_pos.mpr hS
  | @insert i J hi ih =>
    rw [card_insert_of_notMem hi,pow_succ']
    apply le_trans (Nat.mul_le_mul_right _ (two_values hS h))
    apply count_slices
    intro u hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    exact ih ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩ (slice hi h (x i))

theorem factor {S : Finset (Row ι)} {J : Finset ι}
    (h : Across S J) (i : ι) (hi : i ∈ J) :
    #(values S i) * 2^(#J-1) ≤ #S := by
  have h2 : Across S (insert i (J.erase i)) := by rwa [insert_erase hi]
  rw [← card_erase_of_mem hi]
  apply count_slices
  intro u hu
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  exact many ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩ (slice (notMem_erase i J) h2 (x i))

end EndCosts
end