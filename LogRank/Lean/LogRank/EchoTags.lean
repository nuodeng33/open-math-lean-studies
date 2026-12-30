module

public import LogRank.ErasureThreshold
public import LogRank.EchoNet

/-! A short list can test every label against every different row
type. Low ordinary rank bounds the number of strictly positive traces
even when all untested values and all zero scores are arbitrary. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Echo

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture
variable {X Y Z E I : Type} {f : X → Y → Bool} {a b d h k m n r s t : ℕ}


open Erasure
def tag (M : Matrix X Y ℝ) (z : Fin m → Y) (i : X) :=
  univ.filter fun j => 0 < M i (z j)

@[simp] theorem mem_tag (M : Matrix X Y ℝ) (z : Fin m → Y) (i : X) (j : Fin m) :
    j ∈ tag M z i ↔ 0 < M i (z j) := by simp [tag]

theorem count [Fintype X] [Fintype Y] (M : Matrix X Y ℝ) (z : Fin m → Y) (hk : M.rank ≤ k) :
    (univ.image (tag M z)).card ≤ (m+1)^k := by
  let L := Mᵀ.submatrix z id
  let g (j : Fin m) (i : X) := decide (0 < L j i)
  have hl : L.rank ≤ k := (rank_submatrix_le ..).trans ((rank_transpose M).trans_le hk)
  have hv : Reads L g := by intro j i; simp [g]
  let e := Function.Embedding.refl (Fin m)
  apply le_trans _ (Erasure.Small.count (hv.small hl) e)
  apply card_le_card
  rintro _ hm
  obtain ⟨i,_,rfl⟩ := mem_image.mp hm
  refine mem_patterns.mpr ⟨i,fun _ => rfl,?_⟩
  ext j
  simp [g,L,e]

variable [Fintype Y] [Nonempty Y]

def length (r s : ℕ) := (s * (2*(r+1))) * (2*r+1)

theorem sample [Fintype X] (hr : (bitMatrix f).rank ≤ r)
    (M : Matrix I Y ℝ) [Fintype I] (hi : Fintype.card I ≤ 2^r)
    (hs : 0 < s) (w : Bool) :
    ∃ z : Fin (length r s) → Y, ∀ i x,
      (∀ j, 0 < M i (z j) → f x (z j) = w) →
      s*(2*(r+1)) * ((univ.filter fun y => 0 < M i y).filter fun y => f x y ≠ w).card <
        Fintype.card Y := by
  let A (p : I × Set.range f) :=
    (univ.filter fun y => 0 < M p.1 y).filter fun y => p.2.val y ≠ w
  have he : Fintype.card (I × Set.range f) < 2^(2*r+1) := by
    rw [Fintype.card_prod,pow_succ,two_mul,pow_add]
    have hc := Nat.mul_le_mul hi ((row_card f).trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) hr))
    have hh : 0 < 2^r * 2^r := by positivity
    omega
  obtain ⟨z,hz⟩ := hit A (by positivity : 0 < s*(2*(r+1))) he
  refine ⟨z,fun i x hx => ?_⟩
  by_contra! hn
  obtain ⟨j,hj⟩ := hz (i,⟨_,Set.mem_range_self x⟩) hn
  obtain ⟨hy,hh⟩ := mem_filter.mp hj
  exact hh (hx j (mem_filter.mp hy).2)

end LogRank.Echo
