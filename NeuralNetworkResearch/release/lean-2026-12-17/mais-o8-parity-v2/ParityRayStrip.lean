import ParityRayRational

/-! An affine approximation with a certified sparse error strip.
The count/coin/price moments are the kernel-verified donor grid.
Each coin has at most sixteen possible errors, by injectivity mod 16. -/
namespace MAIS.CoinLine.ParityIsolation.Select
open Finset
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed
set_option maxRecDepth 4096
set_option maxHeartbeats 700000


def tilt (d j : ℤ) (r k : ℕ) : ℤ :=
  d*((r:ℤ)-713)+j*(827-(k:ℤ))
def affine (m d j : ℤ) (r k : ℕ) : ℤ :=
  let h := Length827Grid.height k r
  if 0 ≤ h then
    let f := m*h+tilt d j r k
    (if k < r then f else 0) - (if r < k then f else 0)
  else 0

open private MAIS.CoinLine.ParityIsolation.Select.rect_sum from ParityRayDeficit in
theorem affine_total (m d j : ℤ) :
    (∑ i ∈ range 827, ∑ r ∈ range 828, affine m d j r (i+1)) =
    762055129*m - 24243150*d + 144745595*j := by
  have h0 (k : ℕ) : affine m d j k k = 0 := by simp [affine]
  rw [MAIS.CoinLine.ParityIsolation.Select.rect_sum (n:=827) _ h0]
  have he (i : Site) : affine m d j (p i) (c i) =
      -(m * cell .balance i) - d*(cell .price i - 713*cell .count i) -
        j*(827*cell .count i - cell .coin i) := by
    simp only [affine,cell,H,Length827Grid.term,tilt,labelZ]
    rcases lt_or_gt_of_ne (encoded i).2.2.2.1 with h|h <;>
      by_cases h0 : 0 ≤ Length827Grid.height (c i) (p i) <;>
        simp [h,h.not_gt,h0] <;> ring
  change (∑ i : Site, affine m d j (p i) (c i)) = _
  simp only [he,sum_sub_distrib,sum_neg_distrib,←mul_sum,grid_bridge,Length827Grid.totals]
  ring

def strip (k : ℕ) := (range 828).filter fun r => |Length827Grid.height k r| ≤ 94

theorem strip_card (k : ℕ) : (strip k).card ≤ 16 := by
  suffices (strip k).card ≤ (range 16).card by simpa using this
  apply card_le_card_of_injOn (fun r => r % 16)
  · intro r _
    exact mem_range.mpr (Nat.mod_lt _ (by decide))
  · intro r hr s hs he
    obtain ⟨_,hr'⟩ := mem_filter.mp hr
    obtain ⟨_,hs'⟩ := mem_filter.mp hs
    rw [abs_le,Length827Grid.height] at hr' hs'
    dsimp only at he
    omega

private theorem tilt_bound {r k : ℕ} (hk : k ≤ 827) {d j l : ℤ}
    (hr : |(r:ℤ)-713| ≤ l) :
    |tilt d j r k| ≤ l*|d|+827*|j| := by
  unfold tilt
  refine le_trans (abs_add_le ..) ?_
  rw [abs_mul,abs_mul,mul_comm l,mul_comm 827]
  exact add_le_add (mul_le_mul_of_nonneg_left hr (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (by rw [abs_le];omega) (abs_nonneg _))

def err (m d j : ℤ) (r k : ℕ) : ℤ :=
  signedH (-7195*m-713*d) (12*m+d) (5*m+j) r k - affine m d j r k

private theorem local_err (m d j : ℤ) (hm : 17 ≤ m) (hd : 113*|d| ≤ 7*m)
    (hj : |j| ≤ 1) {r k : ℕ} (hr : r < 828) (hk : k ≤ 827) :
    |err m d j r k| ≤ if r ∈ strip k then 466*|d|+827*|j| else 0 := by
  let H := Length827Grid.height k r
  have hx : posH (-7195*m-713*d) (12*m+d) (5*m+j) r k =
      max (m*H+tilt d j r k) 0 := by
    unfold posH H Length827Grid.height tilt
    congr 1
    ring
  have hs : r ∈ strip k ↔ |H| ≤ 94 :=
    show r ∈ strip k ↔ |Length827Grid.height k r| ≤ 94 by
      simp only [strip,mem_filter,mem_range,hr,true_and]
  have hl : |tilt d j r k| ≤ 94*m := by
    have he := tilt_bound (d:=d) (j:=j) hk (by rw [abs_le];omega : |(r:ℤ)-713| ≤ 713)
    omega
  have hsign : 0 ≤ H → 0 ≤ m*H := fun h => mul_nonneg (by omega) h
  have hneg : ¬0 ≤ H → m*H ≤ 0 := fun h => mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
  unfold err signedH affine
  rw [hx,if_congr hs rfl rfl]
  change |((if k < r then max (m*H+tilt d j r k) 0 else 0) -
      (if r < k then max (m*H+tilt d j r k) 0 else 0)) -
      (if 0 ≤ H then (if k < r then m*H+tilt d j r k else 0) -
        (if r < k then m*H+tilt d j r k else 0) else 0)| ≤ _
  by_cases hb : |H| ≤ 94
  · have hv : |(r:ℤ)-713| ≤ 466 := by
      rw [abs_le] at hb ⊢
      unfold H Length827Grid.height at hb;omega
    have he := tilt_bound (d:=d) (j:=j) hk hv
    rw [abs_le] at he
    rw [if_pos hb,abs_le]
    by_cases hh : 0 ≤ H
    · have := hsign hh
      rw [if_pos hh]
      split_ifs <;> omega
    · have := hneg hh
      rw [if_neg hh]
      split_ifs <;> omega
  · rw [if_neg hb]
    rw [abs_le] at hb hl
    push Not at hb
    by_cases hh : 0 ≤ H
    · have hp : 0 ≤ m*H+tilt d j r k := by
        have := mul_le_mul_of_nonneg_left (show 94 ≤ H by omega) (show 0 ≤ m by omega)
        omega
      rw [if_pos hh,max_eq_left hp];simp
    · have hp : m*H+tilt d j r k ≤ 0 := by
        have := mul_le_mul_of_nonneg_left (show H ≤ -94 by omega) (show 0 ≤ m by omega)
        omega
      rw [if_neg hh,max_eq_right hp];simp

theorem linearization (m d j : ℤ) (hm : 17 ≤ m) (hd : 113*|d| ≤ 7*m)
    (hj : |j| ≤ 1) :
    |deficit (-7195*m-713*d) (12*m+d) (5*m+j) -
       (762055129*m-24243150*d+144745595*j)| ≤ 827*16*(466*|d|+827*|j|) := by
  rw [←affine_total,deficit]
  simp_rw [←sum_sub_distrib]
  change |∑ i ∈ range 827, ∑ r ∈ range 828, err m d j r (i+1)| ≤ _
  refine le_trans (abs_sum_le_sum_abs ..) ?_
  let E := 466*|d|+827*|j|
  have hE : 0 ≤ E := by unfold E;positivity
  calc
    _ ≤ ∑ _i ∈ range 827, 16*E := by
      apply sum_le_sum
      intro i hi
      have hi' := mem_range.mp hi
      refine le_trans (abs_sum_le_sum_abs ..) ?_
      have h : (∑ r ∈ range 828, |err m d j r (i+1)|) ≤
          ∑ r ∈ range 828, if r ∈ strip (i+1) then E else 0 :=
        sum_le_sum fun r hr => local_err m d j hm hd hj (mem_range.mp hr) (by omega)
      refine le_trans h ?_
      rw [←sum_filter,show {r ∈ range 828 | r ∈ strip (i+1)} = strip (i+1) by
        ext; simp only [strip,mem_filter,and_self_left],sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast strip_card (i+1)) hE
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul];unfold E;push_cast;ring

#print axioms affine_total
#print axioms strip_card
#print axioms linearization
end MAIS.CoinLine.ParityIsolation.Select
