module

public import LogRank.TwinMinor
public import LogRank.CubeEnergy

/-!
Fixing the coordinates outside two disjoint invertible minors makes the
selected answers a translated sum of two linear images of bit cubes.
Only 2^k different sums can occur in a valid fiber.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank.TwinMinor
open Finset

variable {Y : Type} {r k : ℕ} {A : Matrix Y (Fin r) ℝ}

def occupied (W : TwinMinor A k) :=
  (univ.map W.left) ∪ (univ.map W.right)

theorem disjoint_blocks (W : TwinMinor A k) : Disjoint (univ.map W.left) (univ.map W.right) := by
  refine Finset.disjoint_left.mpr fun p hp hq => ?_
  obtain ⟨i, _, rfl⟩ := mem_map.mp hp
  obtain ⟨j, _, he⟩ := mem_map.mp hq
  exact W.disjoint i j he.symm

theorem count_occupied (W : TwinMinor A k) : W.occupied.card = k+k := by
  rw [occupied, card_union_of_disjoint W.disjoint_blocks]
  simp

def admissible (A : Matrix Y (Fin r) ℝ) (x : Fin r → Bool) : Prop :=
  ∀ y : Y, ∃ b : Bool, (A.mulVec (bitVector x)) y = if b then 1 else 0

def remaining (W : TwinMinor A k) (x : Fin r → Bool) : ↥(W.occupiedᶜ) → Bool :=
  fun i => x i.val

def splitValue (W : TwinMinor A k) (x : Fin r → Bool) :
    (Fin k → ℝ) × (Fin k → ℝ) :=
  ((A.submatrix W.pick W.left).mulVec (bitVector (x ∘ W.left)),
    (A.submatrix W.pick W.right).mulVec (bitVector (x ∘ W.right)))

theorem splitValue_eq (W : TwinMinor A k) {x x' : Fin r → Bool}
    (h : W.remaining x = W.remaining x') (he : W.splitValue x = W.splitValue x') :
    x = x' := by
  have hl := bitVector_injective (W.left_inj (congrArg Prod.fst he))
  have hr := bitVector_injective (W.right_inj (congrArg Prod.snd he))
  funext i
  by_cases hi : i ∈ W.occupied
  · rcases mem_union.mp hi with ha | hb
    · obtain ⟨j,_,rfl⟩ := mem_map.mp ha
      exact congrFun hl j
    · obtain ⟨j,_,rfl⟩ := mem_map.mp hb
      exact congrFun hr j
  · exact congrFun h ⟨i,mem_compl.mpr hi⟩

def restValue (W : TwinMinor A k) (x : Fin r → Bool) (j : Fin k) :=
  ∑ i ∈ W.occupiedᶜ, A (W.pick j) i * bitVector x i

theorem restValue_eq (W : TwinMinor A k) {x x' : Fin r → Bool}
    (h : W.remaining x = W.remaining x') : W.restValue x = W.restValue x' := by
  funext j
  apply Finset.sum_congr rfl
  intro i hi
  have hz : x i = x' i := congrFun h ⟨i,hi⟩
  simp only [bitVector,hz]

theorem splitValue_add (W : TwinMinor A k) (x : Fin r → Bool) (j : Fin k) :
    (W.splitValue x).1 j + (W.splitValue x).2 j + W.restValue x j =
      A.mulVec (bitVector x) (W.pick j) := by
  have ht := Finset.sum_add_sum_compl W.occupied
    (fun i => A (W.pick j) i * bitVector x i)
  rw [occupied, sum_union W.disjoint_blocks, sum_map, sum_map] at ht
  exact ht

theorem fixed_bound (W : TwinMinor A k) (S : Finset (Fin r → Bool))
    (hS : ∀ x ∈ S, admissible A x) (z : Fin r → Bool)
    (hf : ∀ x ∈ S, W.remaining x = W.remaining z) :
    S.card ^ 2 ≤ 12 ^ k := by
  classical
  let L := cubeImage fun w => (A.submatrix W.pick W.left).mulVec (bitVector w)
  let R := cubeImage fun w => (A.submatrix W.pick W.right).mulVec (bitVector w)
  let C := cubeImage fun w : Fin k → Bool => bitVector w - W.restValue z
  have hC : C.card ≤ 2^k := by
    apply card_image_le.trans
    simp
  have hcount : S.card ≤ ((L ×ˢ R).filter (fun v => v.1 + v.2 ∈ C)).card := by
    apply card_le_card_of_injOn W.splitValue
    · intro x hx
      refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_image.mpr
        ⟨_,mem_univ _,rfl⟩,mem_image.mpr ⟨_,mem_univ _,rfl⟩⟩,?_⟩
      choose b hb using hS x hx
      refine mem_image.mpr ⟨b ∘ W.pick,mem_univ _,?_⟩
      rw [← W.restValue_eq (hf x hx), sub_eq_iff_eq_add]
      funext j
      simp only [Pi.add_apply,W.splitValue_add, hb, bitVector, Function.comp_apply]
    · intro x hx x' hx' he
      exact W.splitValue_eq ((hf x hx).trans (hf x' hx').symm) he
  have hh : ((L ×ˢ R).filter (fun v => v.1 + v.2 ∈ C)).card ^ 2 ≤ C.card * 6 ^ k :=
    count_sums (linear_cube_energy _ W.left_inj) (linear_cube_energy _ W.right_inj) C
  refine (Nat.pow_le_pow_left hcount 2).trans (hh.trans ?_)
  rw [show (12 : ℕ) = 2*6 by decide,mul_pow]
  exact Nat.mul_le_mul_right _ hC

end LogRank.TwinMinor
