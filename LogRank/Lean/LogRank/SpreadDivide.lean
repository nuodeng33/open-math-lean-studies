module

public import LogRank.SpreadColor

/-! Independent row and column labels followed by one local bit per party. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Spread

open Finset Real
open scoped Classical
variable {A B C D I G : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype I] [Fintype G]

open Matrix Module LogRankConjecture ProductGrowth
variable {X Y : Type} [Fintype X] [Fintype Y]

/-- Each party chooses its public label before seeing the other label.
In each resulting block the sign matrix is an outer product. -/
def Divided (f : X → Y → Bool) (n : ℕ) :=
  ∃ (P Q : Type) (_ : Fintype P) (_ : Fintype Q) (p : X → P) (q : Y → Q)
    (u : X → Q → ZMod 2) (v : P → Y → ZMod 2),
    Fintype.card P * Fintype.card Q ≤ n ∧
      ∀ x y, word f y x = u x (q y) + v (p x) y

theorem divide_by_key {f : X → Y → Bool} {S : Finset (Word X)}
    (hf : labels f ⊆ S) (C : Finset (Word X)) (c : Word X) {n : ℕ}
    (ht : Fintype.card (Set.range (key C c)) * (S.image (color C c)).card ≤ n) :
    Divided f n := by
  let P := Set.range (key C c)
  let Q := ↥(S.image (color C c))
  let p : X → P := Set.rangeFactorization (key C c)
  let q (y : Y) : Q := ⟨color C c (word f y),mem_image_of_mem _ (hf (in_labels f y))⟩
  let u (x : X) (j : Q) := j.val x
  let v (i : P) (y : Y) := word f y (representative (key C c) i)
  refine ⟨P,Q,inferInstance,inferInstance,p,q,u,v,?_,?_⟩
  · simpa only [P,Q,Fintype.card_coe] using ht
  intro x y
  change word f y x = word f y x + word f y (owner C c x) + word f y (owner C c x)
  rw [add_assoc,bsum,add_zero]

theorem separate_cost {m n u v r K : ℕ} (hp : 0 < u) (hq : 0 < v)
    (ha : m*u ≤ r*n) (hb : n*v ≤ K^514 * u * u) {j : ℕ}
    (hc : j*u ≤ K*v) : m*j ≤ r*K^515 := by
  apply le_of_mul_le_mul_right _ (Nat.mul_pos (Nat.mul_pos hp hp) hq)
  calc
    _ = m*u*(j*u)*v := by ring
    _ ≤ r*n*(K*v)*v := Nat.mul_le_mul_right _ (Nat.mul_le_mul ha hc)
    _ = r*K*(n*v)*v := by ring
    _ ≤ r*K*(K^514*u*u)*v := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hb)
    _ = _ := by rw [pow_succ];ring

/-- An arbitrary finite family of candidate columns can contain the given
table. Both its ordinary sign rank and its binary sumset are charged. -/
theorem divided {f : X → Y → Bool} {S : Finset (Word X)} {K : ℕ}
    (hs : S.Nonempty) (hf : labels f ⊆ S)
    (hk : 0 < K) (hd : (sums S S).card ≤ K*S.card) :
    Divided f (width S * K^515) := by
  obtain ⟨C,L,hc,hu,hl,ha,he⟩ := density (binary_word X) hs hk hd
  obtain ⟨c,hc'⟩ := hc
  apply divide_by_key hf C c
  exact separate_cost (card_pos.mpr ⟨c,hc'⟩) (card_pos.mpr hs)
    (key_count hc' hu hl ha) he ((color_count hu c).trans hd)

end LogRank.Spread
