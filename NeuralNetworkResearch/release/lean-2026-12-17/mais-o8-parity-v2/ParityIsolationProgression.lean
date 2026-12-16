import ParityIsolationTop
import Mathlib.Algebra.BigOperators.Intervals
/-! # §2 top affine progression and exact Diophantine constraint. -/
noncomputable section
namespace MAIS.CoinLine.ParityIsolation
open Finset
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed

private theorem twice_AP (b μ : ℤ) (n : ℕ) :
    2*(∑ j ∈ range n, (μ+b*j)) = (n:ℤ)*(((n:ℤ)-1)*b+2*μ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem top_progression {b v : ℤ} {N : ℕ} (hb : 0 < b) (hv : v ≤ b)
    (h : ∃ i < N, 0 < v+b*i) :
    ∃ (n : ℕ) (μ : ℤ), 0 < n ∧ n ≤ N ∧ 0 < μ ∧ μ ≤ b ∧
      (2*(∑ j ∈ range N, max (v+b*j) 0) = (n:ℤ)*(((n:ℤ)-1)*b+2*μ)) ∧
      μ = v+b*((N:ℤ)-n) := by
  classical
  let P (i : ℕ) := 0 < v+b*i
  have he : ∃ i, P i := by obtain ⟨i,_,hi⟩ := h;exact ⟨i,hi⟩
  let k := Nat.find he
  have hk : k < N := by obtain ⟨i,hi,hpi⟩ := h; exact (Nat.find_min' he hpi).trans_lt hi
  let μ := v+b*k
  have hμ : 0 < μ := Nat.find_spec he
  have hμ' : μ ≤ b := by
    cases h0 : k with
    | zero => simpa [μ,h0] using hv
    | succ i =>
      have hi : i < k := by rw [h0];omega
      have hw : v+b*i ≤ 0 := le_of_not_gt (Nat.find_min he hi)
      dsimp only [μ]
      rw [h0]
      push_cast
      linarith only [hw]
  let n := N-k
  have hn : 0 < n := Nat.sub_pos_of_lt hk
  have hkn : k+n = N := by unfold n;omega
  have hsplit : (∑ j ∈ range N, max (v+b*j) 0) = ∑ j ∈ range n, (μ+b*j) := by
    rw [←hkn,Finset.sum_range_add]
    have h0 : (∑ j ∈ range k, max (v+b*j) 0) = 0 := by
      refine sum_eq_zero fun j hj => ?_
      exact max_eq_right (le_of_not_gt (Nat.find_min he (mem_range.mp hj)))
    rw [h0,zero_add]
    refine sum_congr rfl fun j hj => ?_
    have hh : v+b*(k+j:ℕ) = μ+b*j := by dsimp [μ];push_cast;ring
    rw [hh,max_eq_left]
    positivity
  refine ⟨n,μ,hn,Nat.sub_le ..,hμ,hμ',?_,?_⟩
  · rw [hsplit,twice_AP]
  · have heq : (k:ℤ)+n = N := by exact_mod_cast hkn
    dsimp [μ]
    linear_combination b*heq

theorem some_tie_below_top {U : Hidden} (P : Primitive U) {i j : Site}
    (hne : i ≠ j) (hi : g U i = 0) (hj : g U j = 0) :
    ∃ t : Site, c t < L ∧ g U t = 0 := by
  have hp : U.2.1 ≠ 0 := by
    rw [P.rep]
    have hs : (P.sign:ℝ) ≠ 0 := by rcases P.sign_spec with hh|hh <;> norm_num [hh]
    have hb := P.b_pos
    exact mul_ne_zero (mul_ne_zero P.lambda_pos.ne' hs) (by positivity)
  have he := different_coin hp hne hi hj
  by_cases h0 : c i < L
  · exact ⟨i,h0,hi⟩
  · have hx : c i = L := ((encoded i).2.2.1).antisymm (le_of_not_gt h0)
    have hx' : c j < L := lt_of_le_of_ne (encoded j).2.2.1 (fun hw => he (hx.trans hw.symm))
    exact ⟨j,hx',hj⟩

def intercept {U : Hidden} (P : Primitive U) (n : ℕ) (μ : ℤ) : ℤ :=
  if P.sign = 1 then P.a*L+μ-((L:ℤ)-n)*P.b else P.a*L+((n:ℤ)-1)*P.b+μ

theorem diophantine_top {U : Hidden} (P : Primitive U) (hb : balanced U)
    (htop : ∃ t : Site, c t = L ∧ 0 < g U t)
    (htie : ∃ i j : Site, i ≠ j ∧ g U i = 0 ∧ g U j = 0) :
    ∃ (n : ℕ) (μ m : ℤ), 0 < n ∧ n ≤ L ∧ 0 < μ ∧ μ ≤ P.b ∧ 0 < m ∧
      (n:ℤ)*(((n:ℤ)-1)*P.b+2*μ) = 2*m*308947 ∧
      (∑ i : Site, chargeTerm P i) = -762055129*m ∧ P.z = intercept P n μ := by
  obtain ⟨m,hm,hT,hC⟩ := top_div_positive P hb htop
  have hsum : (∑ j ∈ range L, max (topHeight P j) 0) = 308947*m := (top_range P).symm.trans hT
  obtain ⟨i,j,hne,hi,hj⟩ := htie
  obtain ⟨k,hk,hk'⟩ := some_tie_below_top P hne hi hj
  obtain ⟨t,ht,ha⟩ := htop
  have hp : p t < L := lt_of_le_of_ne (encoded t).1 (fun h => (encoded t).2.2.2.1 (h.trans ht.symm))
  have ha0 : 0 < topHeight P (p t) := by
    rw [height_cast P] at ha
    have hx : (0:ℤ) < height P t := by
      have he := pos_of_mul_pos_right ha P.lambda_pos.le
      exact_mod_cast he
    simpa only [height,topHeight,ht] using hx
  have hB : (0:ℤ) < P.b := by exact_mod_cast P.b_pos
  have key {v : ℤ} (hv : v ≤ P.b)
      (he : ∃ j < L, 0 < v+P.b*j)
      (hs : (∑ j ∈ range L, max (v+P.b*j) 0) = 308947*m)
      (hv' : ∀ n : ℕ, ∀ μ : ℤ, μ = v+P.b*((L:ℤ)-n) → P.z = intercept P n μ) :
      ∃ (n : ℕ) (μ m : ℤ), 0 < n ∧ n ≤ L ∧ 0 < μ ∧ μ ≤ P.b ∧ 0 < m ∧
        (n:ℤ)*(((n:ℤ)-1)*P.b+2*μ) = 2*m*308947 ∧
        (∑ i : Site, chargeTerm P i) = -762055129*m ∧ P.z = intercept P n μ := by
    obtain ⟨n,μ,hn,hn',hμ,hμ',he,hmu⟩ := top_progression hB hv he
    rw [hs] at he
    refine ⟨n,μ,m,hn,hn',hμ,hμ',hm,?_,hC,hv' n μ hmu⟩
    linarith only [he]
  rcases P.sign_spec with hs|hs
  · let v := topHeight P 0
    have hv : v ≤ P.b := (top_cut_sign P hk' hk).1 hs |>.le.trans hB.le
    have ht0 (j : ℕ) : topHeight P j = v+P.b*j := by
      change topHeight P j = topHeight P 0+P.b*j
      simp only [topHeight,hs,one_mul,Nat.cast_zero,mul_zero,add_zero]
      ring
    refine key hv ⟨p t,hp,ht0 (p t) ▸ ha0⟩ (by simpa only [ht0] using hsum) ?_
    intro n μ hmu
    unfold intercept
    rw [if_pos hs,hmu]
    simp only [v,topHeight,mul_zero,add_zero]
    ring
  · let v := topHeight P (L-1)
    have hN : 1 ≤ L := by decide
    have hv : v ≤ P.b := by
      have hh := (top_cut_sign P hk' hk).2 hs
      unfold v topHeight at *
      rw [hs,Nat.cast_sub hN] at *
      norm_num at *
      linarith only [hh]
    have ht0 (j : ℕ) (hj : j < L) : topHeight P (L-1-j) = v+P.b*j := by
      unfold v topHeight
      rw [hs,Nat.cast_sub (show j ≤ L-1 by omega)]
      ring
    have hp' : L-1-p t < L := by omega
    have hp'' : L-1-(L-1-p t) = p t := by omega
    refine key hv ⟨L-1-p t,hp',by rw [←ht0 _ hp',hp''];exact ha0⟩ ?_ ?_
    · rw [←Finset.sum_range_reflect (fun j => max (topHeight P j) 0) L] at hsum
      refine (?_ : (∑ j ∈ range L, max (v+P.b*j) 0) = _).trans hsum
      apply sum_congr rfl
      intro j hj
      rw [ht0 j (mem_range.mp hj)]
    · intro n μ hmu
      unfold intercept
      rw [if_neg (by rw [hs]; decide),hmu]
      simp only [v,topHeight,hs,neg_mul,one_mul,Nat.cast_sub hN,Nat.cast_one]
      ring

#print axioms diophantine_top

theorem original_visible_top_tuples {η : ℝ} {S : State} {U : Hidden}
    (h : VisibleEnd η S U) (hE : energy (unpack S) ≤ 47/η)
    (htie : ∃ i j : Site, i ≠ j ∧ g U i = 0 ∧ g U j = 0) :
    ∃ (P : Primitive U) (n : ℕ) (μ m : ℤ), 0 < n ∧ n ≤ L ∧ 0 < μ ∧ μ ≤ P.b ∧ 0 < m ∧
      (n:ℤ)*(((n:ℤ)-1)*P.b+2*μ) = 2*m*308947 ∧
      (∑ i : Site, chargeTerm P i) = -762055129*m ∧ P.z = intercept P n μ := by
  obtain ⟨P⟩ := primitive_of_low_visible_end h hE htie
  obtain ⟨n,μ,m,hn⟩ := diophantine_top P h.2.2.1 (h.2.2.2.2.2.2.2.2 hE) htie
  exact ⟨P,n,μ,m,hn⟩

#print axioms original_visible_top_tuples

end MAIS.CoinLine.ParityIsolation
