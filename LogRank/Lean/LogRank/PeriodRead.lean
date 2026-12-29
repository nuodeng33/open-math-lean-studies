module

public import LogRank.PeriodGood

/-! For each good tuple an arbitrary unit test may be chosen separately at every point. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Periods

open Finset Matrix Compression Moment
open scoped Classical
variable {A B I J G X Y : Type} [Fintype A] [Fintype B] [Fintype I] [Fintype J]
  [Fintype G] [Fintype X] [Fintype Y] {p q k t n : ℕ}


variable {F : G → I → Matrix J J ℝ}

theorem avg_move [AddGroup G] (a : G) (f : G → ℝ) :
    avg univ (fun y => f (y+a)) = avg univ f := by
  have h : (∑ y, f (y+a)) = ∑ y, f y := Equiv.sum_comp (Equiv.addRight a) f
  rw [avg,avg,h]

theorem good_test [AddGroup G] (hs : ∀ y i, (F y i)ᵀ = F y i)
    {s : Samples k I} (hg : s ∈ good F k)
    {S : Finset G} (hn : S.Nonempty) (ht : Fintype.card G ≤ t * S.card)
    (hp : 2 * t * Fintype.card J ≤ 2^(2*2^k))
    (v : G → J → ℝ) (hv : ∀ y ∈ S, en (v y) ≤ 1) (a : G) :
    avg S (fun y => |response (deviation (F (y+a)) s) (v y)|) ≤
      (2048*((2^k:ℕ):ℝ))⁻¹ := by
  let f (y : G) := |response (deviation (F (y+a)) s) (v y)|
  have he (y : G) (hy : y ∈ S) : f y ^ (2*2^k) ≤ score F k s (y+a) :=
    trace_test (deviation_symm (hs (y+a)) s) (hv y hy) k
  have hh := avg_part hn ht (f := fun y => score F k s (y+a))
    (fun y => score_nn hs _ _)
  rw [avg_move a (score F k s)] at hh
  have hm := (mem_filter.mp hg).2
  have hb := (avg_mono he).trans (hh.trans
    ((mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg t)).trans (scaled_price hp)))
  have hu := avg_dyadic hn f (k+1)
  rw [pow_succ'] at hu
  exact le_of_pow_le_pow_left₀ (by positivity : 2*2^k ≠ 0) (by positivity) (hu.trans hb)

omit [Fintype A] in
theorem avg_diff {S : Finset A} (f g : A → ℝ) {δ : ℝ}
    (he : avg S (fun x => |f x - g x|) ≤ δ) :
    avg S f ≤ avg S g + δ := by
  have hm := (avg_mono (U := S) (fun x _ => le_abs_self (f x - g x))).trans he
  rw [avg_sub] at hm
  exact sub_le_iff_le_add'.mp hm

omit [Fintype G] in
theorem response_sub (M N : Matrix J J ℝ) (v : J → ℝ) :
    response (M-N) v = response M v - response N v := by
  rw [response,Matrix.sub_mulVec,dotProduct_sub]
  rfl

end LogRank.Periods
