module

public import LogRank.WeaveWords

/-! The exact binomial expansion in the number of misplaced letters. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Weave

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Real BlockTilt
variable {s t c₀ d₀ ρ : ℝ}

variable [Fintype Z] [DecidableEq Z] {A B : Finset Z}
variable [Fintype I]

def piece (u v w z : I → ℝ) (h n m j : ℕ) : ℝ :=
  (u ⬝ᵥ w)^(m-j) * (u ⬝ᵥ z)^(h-(m-j)) *
        ((v ⬝ᵥ w)^j * (v ⬝ᵥ z)^(n-j))

theorem piece_dot (u v w z : I → ℝ)
    (ha : A.card = h) (hr : Aᶜ.card = n) (hb : B.card = m)
    (hd : (B \ A).card = k) :
    word u v A ⬝ᵥ word w z B = piece u v w z h n m k := by
  have hk : (Aᶜ ∩ B).card = k := by rw [inter_comm,← sdiff_eq_inter_compl]; exact hd
  have ht : (A ∩ B).card = m-k := by
    rw [inter_comm]
    have := card_sdiff_add_card_inter B A
    omega
  have hu : (A \ B).card = h-(m-k) := by
    have := card_sdiff_add_card_inter A B
    omega
  have hx : (Aᶜ \ B).card = n-k := by
    have := card_sdiff_add_card_inter Aᶜ B
    omega
  rw [word_dot,ht,hk,hu,hx]
  rfl

def pairing (u v w z : I → ℝ) (h n m : ℕ) :=
  ∑ j ∈ range (min m n + 1),
    (h.choose (m-j):ℝ) * n.choose j * piece u v w z h n m j

theorem row (u v w z : I → ℝ) (ha : A.card = h) (hr : Aᶜ.card = n) :
    word u v A ⬝ᵥ packet Z w z m = pairing u v w z h n m := by
  have ht (B) (hB : B ∈ powersetCard m (univ : Finset Z)) :
      (B \ A).card ∈ range (min m n + 1) := by
    rw [← hr]
    exact dist_range (mem_powersetCard.mp hB).2
  rw [packet,dotProduct_sum,← sum_fiberwise_of_maps_to ht]
  apply sum_congr rfl
  intro j hj
  have hm := (le_min_iff.mp (Nat.le_of_lt_succ (mem_range.mp hj))).1
  have he (B : Finset Z)
      (hB : B ∈ (powersetCard m univ).filter fun B => (B \ A).card = j) :
      word u v A ⬝ᵥ word w z B = piece u v w z h n m j :=
    piece_dot u v w z ha hr (mem_powersetCard.mp (mem_filter.mp hB).1).2 (mem_filter.mp hB).2
  rw [sum_congr rfl he,sum_const,layer_size A hm,ha,hr,nsmul_eq_mul,Nat.cast_mul]

theorem packet_dot (u v w z : I → ℝ) (hd : Fintype.card Z = h+n) (m : ℕ) :
    packet Z u v h ⬝ᵥ packet Z w z m =
      ((h+n).choose h:ℝ) * pairing u v w z h n m := by
  have he (A : Finset Z) (hA : A ∈ powersetCard h univ) :
      word u v A ⬝ᵥ packet Z w z m = pairing u v w z h n m := by
    have ha := (mem_powersetCard.mp hA).2
    exact row u v w z ha (by rw [card_compl,ha,hd]; omega)
  rw [packet,sum_dotProduct,sum_congr rfl he,sum_const,card_powersetCard,
    card_univ,hd,nsmul_eq_mul]

end LogRank.Weave
