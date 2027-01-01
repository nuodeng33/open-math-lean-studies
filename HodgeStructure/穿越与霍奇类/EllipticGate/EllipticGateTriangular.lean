import EllipticGateSplit

namespace EllipticGate

variable {I H K : Type*} [Field K] [AddCommGroup H] [Module K H]
  (s : System K H I)
variable [CharZero K]
variable (A : Submodule K H) (ident : ∀ i, full s i = A)
include ident

theorem invisible (i : I) {x : H} (hx : x ∈ A) : s.L i x = 0 :=
  total_zero s ((ident i).symm ▸ hx : x ∈ full s i) i

theorem disjoint_aux {i j : I} (hne : i ≠ j) {x y : H}
    (hx : x ∈ reading s i) (hy : y ∈ reading s j)
    (hd : x - y ∈ A) : x ∈ A ∧ y ∈ A := by
  have hi := invisible s A ident i hd
  have hj := invisible s A ident j hd
  rw [map_sub, foreign s hne.symm hy,sub_zero] at hi
  rw [map_sub, foreign s hne hx,zero_sub,neg_eq_zero] at hj
  exact ⟨erase_one s A ident i hx hi,erase_one s A ident j hy hj⟩

theorem blocks_unique (J : Finset I) (h k : I → H)
    (hr : ∀ j ∈ J, h j ∈ reading s j) (kr : ∀ j ∈ J, k j ∈ reading s j)
    (hs : (∑ j ∈ J, h j) - (∑ j ∈ J, k j) ∈ A) :
    ∀ i ∈ J, h i - k i ∈ A := by
  rw [← Finset.sum_sub_distrib] at hs
  exact (splits s A ident J (fun j => h j - k j)
    (fun j hj => (reading s j).sub_mem (hr j hj) (kr j hj))).mp hs

end EllipticGate
