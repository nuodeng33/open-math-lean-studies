import ParityOppositeNeutralHeader
import ParityHeaderCore

noncomputable section
namespace MAIS.CoinLine.Parity.SingleTail.Neutral
open Mixed Finset
open MAIS.CoinLine.Parity.Original
attribute [local irreducible] live
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

theorem real_denom (c : ℕ) : (denom c:ℝ)=(c:ℝ)*(827-(c:ℝ)) := by
  unfold denom
  push_cast
  norm_num

theorem denom_pos {c : ℕ} (hc : 1≤c) (hc' : c≤826) : 0<(denom c:ℝ) := by
  rw [real_denom]
  have h1 : (1:ℝ)≤c := by exact_mod_cast hc
  have h2 : (c:ℝ)≤826 := by exact_mod_cast hc'
  exact mul_pos (by linarith) (by linarith)

theorem actual_header_window {U : Hidden} {t : Site}
    (ht : g U t=0) (huniq : ∀ j, j≠t → g U j≠0) (hOff : c t≠L)
    (hTop : ∃ j : Site, c j=L ∧ 0<g U j)
    (hProbe : 0<gate U (probe L)) :
    ∃ s : Bool, ∃ n : ℕ, 0<n ∧ n≤827 ∧
      (if s then 0<U.2.1 else U.2.1<0) ∧
      top2 s (p t) (c t) n=2*(∑ i ∈ (live L U).filter (fun i => c i=L),cellZ t i) ∧
      (n<827 →
        (lower s (p t) (c t) n:ℝ) < (U.2.2/U.2.1)*(denom (c t):ℝ) ∧
        (U.2.2/U.2.1)*(denom (c t):ℝ) < (upper s (p t) (c t) n:ℝ)) := by
  obtain ⟨n,hn,hnL,hs⟩ := top_support_chart ht huniq hOff hTop
  have hn' : n≤827 := hnL
  have hB := tie_price_nonzero ht huniq
  rw [tie_slope_probe ht hB] at hProbe
  let p0 : ℝ := p t
  let c0 : ℝ := c t
  let r : ℝ := U.2.2/U.2.1
  let d : ℝ := 827-c0
  have hcn := (encoded t).2.1
  have hcm := (encoded t).2.2.1
  have hcm' : c t≤826 := by unfold L at *; omega
  have hc0 : 0<c0 := by unfold c0; exact_mod_cast (show 0<c t by omega)
  have hd0 : 0<d := by
    have hx : (c t:ℝ)≤826 := by exact_mod_cast hcm'
    unfold d c0
    linarith
  have hDen : (denom (c t):ℝ)=c0*d := real_denom _
  rcases hs with ⟨hpos,hq0,hq1,hm⟩|⟨hneg,hq0,hq1,hm⟩
  · refine ⟨true,n,hn,hn',hpos,?_,fun hnlt => ?_⟩
    · have H := top_affine_charge (U:=U) (t:=t) (l:=L-n) (n:=n)
        (fun j hj => by have hh := (Length827Grid.interval ..).mp hj; unfold L at *;omega)
        (fun j hj => by rw [hm j hj,Length827Grid.interval]
                        have hp := top_strict_prices_lt j hj
                        omega)
      have he : 2*((L-n:ℕ):ℤ)+(n:ℤ)-1=((1653-n:ℕ):ℤ) := by
        have h0 : ((L-n:ℕ):ℤ)=(827:ℤ)-n := by unfold L at *; omega
        have h1 : ((1653-n:ℕ):ℤ)=(1653:ℤ)-n := by omega
        rw [h0,h1]
        ring
      rw [he] at H
      exact H.symm
    · have q0 : p0-r*d < 827-(n:ℝ) := by
        have hx : ((L-n:ℕ):ℝ)=827-(n:ℝ) := by rw [Nat.cast_sub hnL]; norm_num [L]
        rw [hx] at hq0
        exact hq0
      have q1 : 826-(n:ℝ)<p0-r*d := by
        have hln : n<L := hnlt
        have hx : ((((L-n)-1:ℕ):ℝ))=826-(n:ℝ) := by
          rw [Nat.cast_sub (show 1≤L-n by omega),Nat.cast_sub hnL]
          norm_num [L]
          ring
        have hh := hq1 hln
        rw [hx] at hh
        exact hh
      have hProbe' : r*c0<414-p0 :=
        sub_pos.mp (pos_of_mul_pos_right hProbe hpos.le)
      simp only [lower,upper,if_true,Int.cast_min]
      push_cast
      rw [hDen]
      constructor
      · have hh : p0-827+n <r*d := by linarith only [q0]
        nlinarith only [mul_lt_mul_of_pos_right hh hc0]
      · apply lt_min
        · have hh : r*d<p0-826+n := by linarith only [q1]
          nlinarith only [mul_lt_mul_of_pos_right hh hc0]
        · nlinarith only [mul_lt_mul_of_pos_right hProbe' hd0]
  · refine ⟨false,n,hn,hn',hneg,?_,fun hnlt => ?_⟩
    · have H := top_affine_charge (U:=U) (t:=t) (l:=0) (n:=n)
        (fun j hj => by have hh := (Length827Grid.interval ..).mp hj; omega)
        (fun j hj => by simp only [hm j hj,Length827Grid.interval,Nat.zero_le,true_and,zero_add])
      have he : 2*((0:ℕ):ℤ)+(n:ℤ)-1=((n-1:ℕ):ℤ) := by omega
      rw [he] at H
      exact H.symm
    · have q0 : (n:ℝ)-1<p0-r*d := by
        rw [Nat.cast_sub (show 1≤n by omega),Nat.cast_one] at hq0
        exact hq0
      have q1 : p0-r*d < (n:ℝ) := hq1 hnlt
      have hProbe' : 414-p0<r*c0 := by
        by_contra! hh
        exact hProbe.not_ge (mul_nonpos_of_nonpos_of_nonneg hneg.le (sub_nonneg.mpr hh))
      simp only [lower,upper,if_false,Bool.false_eq_true,Int.cast_max]
      push_cast
      rw [hDen]
      constructor
      · apply max_lt
        · have hh : p0-n<r*d := by linarith only [q1]
          nlinarith only [mul_lt_mul_of_pos_right hh hc0]
        · nlinarith only [mul_lt_mul_of_pos_right hProbe' hd0]
      · have hh : r*d<p0-n+1 := by linarith only [q0]
        nlinarith only [mul_lt_mul_of_pos_right hh hc0]

#print axioms actual_header_window
end MAIS.CoinLine.Parity.SingleTail.Neutral
