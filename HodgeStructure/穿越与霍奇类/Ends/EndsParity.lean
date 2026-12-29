import EndsSlice

open Finset
noncomputable section
namespace EndCosts
open scoped Classical
variable {ι α : Type*} [Fintype α] {v : α → Row ι}

theorem not_three {s : Finset ℤ} (hs : #s ≤ 2) {x y z : ℤ}
    (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : False := by
  have h : ({x,y,z} : Finset ℤ) ⊆ s := by
    intro t ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> assumption
  have h' := (card_le_card h).trans hs
  simp [hxy,hxz,hyz] at h'

theorem neg_live (x : Row ι) (hx : x ∈ live v) : -x ∈ live v := by
  rw [live_iff, opposed, neg_ne_zero]
  exact (live_iff v x).mp hx

theorem neg_value (x : Row ι) (hx : x ∈ live v) (i : ι) :
    -x i ∈ values (live v) i :=
  mem_image_of_mem (fun y : Row ι => y i) (neg_live x hx)

theorem opposite_value (i : ι) (h2 : #(values (live v) i) ≤ 2)
    {x y : Row ι} (hx : x ∈ live v) (hy : y ∈ live v) (hn : y i ≠ x i) :
    y i = -x i := by
  have ax : x i ∈ values (live v) i := mem_image_of_mem _ hx
  have ay : y i ∈ values (live v) i := mem_image_of_mem _ hy
  by_contra he
  by_cases hz : x i = 0
  · exact not_three h2 ax ay (neg_value y hy i) (by omega) (by omega) (by omega)
  · exact not_three h2 ax ay (neg_value x hx i) (by omega) (by omega) (by omega)

theorem next (h : Hidden v) (i : ι) (h2 : #(values (live v) i) ≤ 2)
    {x : Row ι} (hx : x ∈ live v) :
    ∃ y ∈ live v, off i x y ∧ y i = -x i ∧ mass v y = -mass v x := by
  obtain ⟨y,hy,her,hn⟩ := across h {i} x hx i (by simp)
  have hb := opposite_value i h2 hx hy hn
  have hne : y ≠ x := fun e => hn (congrFun e i)
  have eq : (live v).filter (off i x) = {y,x} := by
    ext w
    rw [mem_filter, mem_insert,mem_singleton]
    constructor
    · rintro ⟨hw,ho⟩
      by_cases he : w i = x i
      · exact Or.inr (funext fun j => if hj : j = i then hj.symm ▸ he else (ho j hj).symm)
      · have he' := opposite_value i h2 hx hw he
        left
        funext j
        by_cases hj : j = i
        · subst j; exact he'.trans hb.symm
        exact (ho j hj).symm.trans (her j hj)
    · rintro (rfl | rfl)
      · exact ⟨hy,her⟩
      exact ⟨hx,fun _ _ => rfl⟩
  have hm := marginal h i x
  rw [eq,sum_pair hne] at hm
  exact ⟨_,hy,her,hb,by omega⟩

theorem travel (h : Hidden v) (h2 : ∀ i, #(values (live v) i) ≤ 2)
    {x : Row ι} (hx : x ∈ live v) (J : Finset ι) :
    ∃ y ∈ live v, (∀ j, y j = if j ∈ J then -x j else x j) ∧
      mass v y = (-1:ℤ)^#J * mass v x := by
  induction J using Finset.induction_on with
  | empty => exact ⟨x,hx,by simp,by simp⟩
  | @insert i J hi ih =>
    obtain ⟨w,hw,ht,hf⟩ := ih
    obtain ⟨y,hy,ho,hj,hm⟩ := next h i (h2 i) hw
    refine ⟨y,hy,?_,?_⟩
    · intro j
      by_cases hc : j = i
      · subst j
        simpa [ht i,hi] using hj
      rw [← ho j hc,ht]
      simp [hc]
    · rw [hm,hf,card_insert_of_notMem hi,pow_succ]
      ring

variable [Fintype ι]

theorem third (h : Hidden v) (hp : Even (Fintype.card ι)) :
    ∃ i, 3 ≤ #(values (live v) i) := by
  by_contra he
  have h2 : ∀ i, #(values (live v) i) ≤ 2 := fun i => by_contra fun hn => he ⟨i,by omega⟩
  obtain ⟨x,hx⟩ := has_live h
  obtain ⟨y,hy,ht,hf⟩ := travel h h2 hx univ
  have heq : y = -x := funext fun i => by simpa using ht i
  rw [heq,opposed,card_univ,hp.neg_one_pow,one_mul] at hf
  exact (live_iff v x).mp hx (by omega)

end EndCosts
end