module

public import LogRank.PairLawWeights

/-! The relative deficit bound controls both the counting and edge mass of exceptional vertices, uniformly in the density. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PairLaw

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real Moment JointPick
variable {a b c p δ ε t : ℝ}

variable [Fintype X] [Fintype Y] {S T : Finset X} {g h : X → ℝ}

def regular (g : X → ℝ) (p δ : ℝ) := univ.filter fun i => |g i - p| ≤ δ*p

theorem abs_eq (x y : ℝ) : |x-y| = (x-y) + 2 * max (y-x) 0 := by
  rcases le_total x y with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)];ring
  rw [abs_of_nonneg (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h)];ring

theorem deviation [Nonempty X] (hg : ∀ i, 0 ≤ g i) (he : mean g = p) (hp : 0 ≤ p)
    (hd : tiny n ≤ ε) (hf : ∀ S, tiny n ≤ prob S → (1-ε)*p ≤ Moment.avg S g) :
    mean (fun i => |g i-p|) ≤ 4*ε*p := by
  have hu := (tiny_pos n).le.trans hd
  have hh := charge (g := fun i => max (p-g i) 0) (below hf) (mul_nonneg hu hp) hp
    (fun i => max_le (sub_le_self _ (hg i)) hp) (fun i hi => by
      have hv : (1-ε)*p ≤ g i := le_of_not_gt fun h =>
        hi (mem_filter.mpr ⟨mem_univ _,h⟩)
      exact max_le (by linarith only [hv]) (mul_nonneg hu hp))
  simp only [abs_eq,plus,diff,times,he,const]
  linarith only [hh,mul_le_mul_of_nonneg_left hd hp]

theorem few_bad (hv : mean (fun i => |g i-p|) ≤ 4*δ^2*p)
    (hp : 0 < p) (hd : 0 < δ) :
    prob (regular g p δ)ᶜ ≤ 4*δ := by
  have hx : mean (fun i => δ*p*ind (regular g p δ)ᶜ i) ≤ mean (fun i => |g i-p|) := by
    apply mono
    intro i
    by_cases hi : i ∈ regular g p δ
    · simp [ind,hi]
    have he : δ*p ≤ |g i-p| := (lt_of_not_ge fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)).le
    simpa [ind,hi] using he
  rw [times,chance] at hx
  apply le_of_mul_le_mul_left _ (mul_pos hd hp)
  linarith only [hx,hv]

theorem edge_loss (hv : mean (fun i => |g i-p|) ≤ 4*δ^2*p)
    (hp : 0 < p) (hd : 0 < δ) (ht : δ ≤ 1) :
    mean (fun i => ind (regular g p δ)ᶜ i*g i) ≤ 8*δ*p := by
  have hx : mean (fun i => ind (regular g p δ)ᶜ i*g i) ≤
      mean (fun i => p*ind (regular g p δ)ᶜ i + |g i-p|) := by
    apply mono
    intro i
    by_cases hi : i ∈ regular g p δ
    · simp [ind,hi]
    simp only [ind,mem_compl,hi,not_false_eq_true,ite_true,one_mul,mul_one]
    linarith only [le_abs_self (g i-p)]
  rw [plus,times,chance] at hx
  have hm := mul_le_mul_of_nonneg_left (few_bad hv hp hd) hp.le
  linarith only [hx,hv,hm,mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hd.le ht) hp.le]

end LogRank.PairLaw
