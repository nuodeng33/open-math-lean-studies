import FoldPrime

/-! The symmetric form calculation over any field of characteristic two. -/
namespace FoldOdd
open Finset

variable {I K : Type*} [Fintype I] [CommRing K] [CharP K 2]

theorem diagonal (w : I → I → K) (sw : ∀ i j, w i j = w j i) :
    ∑ i, ∑ j, w i j = ∑ i, w i i := by
  classical
  let f : I × I → K := fun x => w x.1 x.2
  let D : I × I → Prop := fun x => x.1 = x.2
  have rest : ∑ x ∈ univ.filter (fun x => ¬ D x), f x = 0 := by
    refine sum_involution (fun x _ => x.swap) ?_ ?_ ?_ ?_
    · intro ⟨i,j⟩ _
      change w i j + w j i = 0
      rw [sw i j,CharTwo.add_self_eq_zero]
    · intro ⟨i,j⟩ hx _ h
      exact (mem_filter.mp hx).2 (congrArg Prod.fst h.symm)
    · intro ⟨i,j⟩ hx
      exact mem_filter.mpr ⟨mem_univ _,fun h => (mem_filter.mp hx).2 (Eq.symm h)⟩
    · intro x _
      rfl
  have single : ∑ x ∈ univ.filter D, f x = ∑ i, w i i := by
    rw [sum_filter, Fintype.sum_prod_type]
    simp [f,D]
  rw [← Fintype.sum_prod_type' w]
  change ∑ x, f x = _
  rw [← sum_filter_add_sum_filter_not univ D f, rest, single, add_zero]

/-- Two symmetric coefficient matrices pair through the two diagonals. -/
theorem gram (m n : I → I → K)
    (hm : ∀ i j, m i j = m j i) (hn : ∀ i j, n i j = n j i) :
    ∑ i, ∑ j, m i j * n i j = ∑ i, m i i * n i i :=
  diagonal (fun i j => m i j * n i j) fun i j => by rw [hm i j, hn i j]

def quad (m : I → I → K) (v : I → K) : K := ∑ i, ∑ j, v i * m i j * v j

theorem square (m : I → I → K) (v l : I → K)
    (hm : ∀ i j, m i j = m j i) (hl : ∀ i, l i * l i = m i i) :
    quad m v = (∑ i, v i*l i) * (∑ i, v i*l i) := by
  unfold quad
  simp only [sum_mul,mul_sum]
  rw [diagonal (fun i j => v i*m i j*v j) (by
       intro i j; rw [hm i j]; ac_rfl),
      diagonal (fun i j => v j*l j*(v i*l i)) (by intro i j; rw [mul_comm (v i*l i)])]
  apply sum_congr rfl
  intro i _
  rw [← hl i]
  ac_rfl

theorem characteristic (m n : I → I → K) (l : I → K)
    (hm : ∀ i j, m i j = m j i) (hn : ∀ i j, n i j = n j i)
    (hl : ∀ i, l i * l i = m i i) (hid : ∀ i, ∑ j, m i j * n j i = 1) :
    quad n l = Fintype.card I := by
  have tr : ∑ i, ∑ j, m i j * n i j = (Fintype.card I : K) := by
    calc
      _ = ∑ _i : I, (1:K) := by
        refine sum_congr rfl fun i _ => ?_
        rw [← hid i]
        exact sum_congr rfl fun j _ => by rw [hn i j]
      _ = _ := by simp
  unfold quad
  rw [← tr, gram m n hm hn, diagonal]
  · refine sum_congr rfl fun i _ => ?_
    rw [← hl i]
    ac_rfl
  · intro i j
    rw [hn i j]
    ac_rfl

theorem oddUnit (m n : I → I → K) (l : I → K)
    (hm : ∀ i j, m i j = m j i) (hn : ∀ i j, n i j = n j i)
    (hl : ∀ i, l i * l i = m i i) (hid : ∀ i, ∑ j, m i j * n j i = 1)
    (ho : Odd (Fintype.card I)) : quad n l = 1 := by
  rw [characteristic m n l hm hn hl hid]
  obtain ⟨a,ha⟩ := ho
  rw [ha,Nat.cast_add,Nat.cast_mul,CharP.cast_eq_zero K 2,zero_mul,zero_add,Nat.cast_one]

end FoldOdd
