import MosaicFrame

namespace KSMosaic
open Finset

variable {K : Type} [Field K] [CharZero K] {a b f : ℕ}

/-- One block matrix unit in each direction at a rectangular colour. -/
def tile (K : Type) [Field K] (i : Fin a) (j : Fin b)
    (x : Fin b × Fin f) (y : Fin a × Fin f) : K :=
  if x.1 = j ∧ y.1 = i ∧ x.2 = y.2 then 1 else 0

omit [CharZero K] in
theorem tile_pair (i : Fin a) (j : Fin b)
    (x y : Fin a × Fin f) :
    (∑ z : Fin b × Fin f, tile K i j z x * tile K i j z y) =
         if x = y ∧ x.1 = i then (1:K) else 0 := by
  rcases x with ⟨q,k⟩
  rcases y with ⟨u,l⟩
  rw [Fintype.sum_prod_type]
  simp only [tile, Prod.mk.injEq]
  by_cases hi : q = i
  · subst q
    by_cases hu : u = i
    · subst u
      simp [ite_and, mul_ite]
      split_ifs <;> grind
    · simp [hu, Ne.symm hu]
  · simp [hi]

omit [CharZero K] in
theorem colours_left (x y : Fin a × Fin f) :
    (∑ i : Fin a, ∑ j : Fin b, ∑ z : Fin b × Fin f,
               tile K i j z x * tile K i j z y) =
         if x = y then (b:K) else 0 := by
  simp_rw [tile_pair]
  by_cases he : x = y
  · subst y
    simp
  · simp [he]

omit [CharZero K] in
theorem tile_swap (i : Fin a) (j : Fin b)
    (x : Fin b × Fin f) (y : Fin a × Fin f) :
    tile K i j x y = tile K j i y x := by
  simp only [tile]
  split_ifs <;> grind

omit [CharZero K] in
theorem colours_right (x y : Fin b × Fin f) :
    (∑ i : Fin a, ∑ j : Fin b, ∑ z : Fin a × Fin f,
               tile K i j x z * tile K i j y z) =
         if x = y then (a:K) else 0 := by
  rw [sum_comm]
  simp_rw [tile_swap (K:=K) (_ : Fin a) (_ : Fin b)]
  exact colours_left x y

end KSMosaic
