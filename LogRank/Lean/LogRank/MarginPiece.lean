module

public import LogRank.HilbertMargin

/-! The margin may be available only on one large piece of a
given table. All errors are counted in the original input sets. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SignTest

open Finset LogRank.Positive
variable {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool}
    {r B a d : ℕ} {A : Finset X} {D : Finset Y}

omit [Fintype X] [Fintype Y] in
theorem miss_ambient (f : X → Y → Bool) (S : Finset ↥A) (T : Finset ↥D) (b : Bool) :
    misses f (ambient S) (ambient T) b = misses (block f A D) S T b := by
  apply Nat.cast_injective (R := ℝ)
  simp only [miss_total,ambient,sum_map,block]
  rfl

def Patch (f : X → Y → Bool) (r d : ℕ) : Prop :=
  ∃ (S : Finset X) (T : Finset Y) (b : Bool),
    Fintype.card X * Fintype.card Y ≤ 2^d*(S.card*T.card) ∧ r*misses f S T b ≤ S.card*T.card

omit [Fintype X] [Fintype Y] in
theorem inside (h : Patch (block f A D) r d) :
    ∃ S ⊆ A, ∃ T ⊆ D, ∃ b, A.card*D.card ≤ 2^d*(S.card*T.card) ∧
      r*misses f S T b ≤ S.card*T.card := by
  obtain ⟨U,V,b,ht,he⟩ := h
  refine ⟨ambient U,Sparse.ambient_subset _,ambient V,Sparse.ambient_subset _,b,?_⟩
  rw [miss_ambient,stable_ambient_card,stable_ambient_card]
  rw [Fintype.card_coe,Fintype.card_coe] at ht
  exact ⟨ht,he⟩

def Piece (f : X → Y → Bool) (B a : ℕ) : Prop :=
  ∃ (S : Finset X) (T : Finset Y), Fintype.card X*Fintype.card Y ≤ 2^a*(S.card*T.card) ∧
    Separates (block f S T) B

theorem Separates.whole (h : Separates f B) : Piece f B 0 := by
  refine ⟨univ,univ,by simp,?_⟩
  exact h.pull _ _

theorem Piece.extract (h : Piece f B a) (hb : 0 < B) (r : ℕ) :
    Patch f r (a+exponent B r) := by
  obtain ⟨A,D,ha,hh⟩ := h
  obtain ⟨S,_,T,_,c,hs,he⟩ := inside (f := f) (A := A) (D := D)
    (d := exponent B r) (hh.extract hb r)
  refine ⟨S,T,c,?_,he⟩
  rw [pow_add,mul_assoc]
  exact ha.trans (Nat.mul_le_mul_left _ hs)

omit [Fintype X] [Fintype Y] in
theorem side {x y u v : ℕ} (hy : 0 < y) (hp : x*y ≤ 2^d*(u*v)) (hv : v ≤ y) :
    x ≤ 2^d*u := by
  apply Nat.le_of_mul_le_mul_right _ hy
  rw [Nat.mul_assoc (2^d)]
  exact hp.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hv))

end LogRank.SignTest
