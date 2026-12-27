module

public import LogRank.RankRamseyUpper

/-! Choose the last depth for which the constructed forbidden size
still fits the requested integer. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.FourTree

open Finset Grid Signal LogRank.Positive
variable {n t m q N k u p d a : ℕ}

def forbidden (n : ℕ) := 2 * width n

theorem forbidden_ge (n : ℕ) : n < forbidden n := by
  have hp : n+1 ≤ width n := Nat.le_mul_of_pos_left _ (by positivity : 0 < 3^n)
  unfold forbidden
  omega

theorem forbidden_mono : Monotone forbidden := by
  intro i j h
  unfold forbidden width
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) h)
    (Nat.succ_le_succ h))

theorem window_depth (h : forbidden m ≤ d) :
    ∃ n, m ≤ n ∧ forbidden n ≤ d ∧ d < forbidden (n+1) := by
  let S := (range d).filter fun i => forbidden i ≤ d
  have hm : m ∈ S := mem_filter.mpr ⟨mem_range.mpr ((forbidden_ge _).trans_le h),h⟩
  have hs : S.Nonempty := ⟨m,hm⟩
  let n := S.max' hs
  have hn : n ∈ S := max'_mem S hs
  refine ⟨n,le_max' S m hm,(mem_filter.mp hn).2,?_⟩
  by_contra! he
  have hu : n+1 ∈ S := mem_filter.mpr
    ⟨mem_range.mpr ((forbidden_ge _).trans_le he),he⟩
  exact (Nat.lt_succ_self n).not_ge (le_max' S _ hu)

theorem scale_height (hn : 0 < n) (hd : d < forbidden (n+1)) (hp : 0 < d) :
    height d ≤ 7*n := by
  have he : forbidden (n+1) ≤ 2^(3*(n+1)+1) := by
    rw [forbidden,pow_succ' 2]
    exact Nat.mul_le_mul_left _ (width_bounds (Nat.succ_pos n)).2
  have hu := Nat.log_lt_of_lt_pow hp.ne' (hd.trans_le he)
  unfold height
  omega

theorem no_bigger {g : Layer N} (h : ¬ Clique g m) (he : m ≤ d) : ¬ Clique g d := by
  rintro ⟨l,hl⟩
  exact h ⟨(Fin.castLEEmb he).trans l,fun _ _ => hl _ _⟩

theorem gap_at (h : forbidden m ≤ d) (hm : 0 < m) (hN : 2^d ≤ N) :
    ∃ n, m ≤ n ∧ height d ≤ 7*n ∧ ∃ g : Layer N, Function.swap g = g ∧
      (∀ i, g i i = true) ∧ (bitMatrix g).rank^(3^n) ≤ N^(112*2^n) ∧ ¬ Clique g d := by
  obtain ⟨n,hn,hd,hb⟩ := window_depth h
  have hp := hm.trans_le hn
  have hs := scale_height hp hb (hm.trans ((forbidden_ge m).trans_le h))
  have ht : width n ≤ d := by unfold forbidden at hd; omega
  obtain ⟨g,ha,hz,hr,hc⟩ := rank_ramsey hp ((Nat.pow_le_pow_right (by decide) ht).trans hN)
  exact ⟨n,hn,hs,g,ha,hz,hr,no_bigger hc hd⟩

end LogRank.FourTree
