import ParityIsolationProgression

/-! Pairing all off-diagonal sites isolates the surplus zero-price row,
and gives an exact slope bound for either orientation. -/
namespace MAIS.CoinLine.ParityIsolation.Select
open Finset
set_option maxRecDepth 4096
set_option maxHeartbeats 700000
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed

def posH (v u a : ℤ) (r d : ℕ) : ℤ := max (v + u*r + a*(827-d)) 0

def signedH (v u a : ℤ) (r d : ℕ) : ℤ :=
  (if d < r then posH v u a r d else 0) - (if r < d then posH v u a r d else 0)

def deficit (v u a : ℤ) : ℤ :=
  ∑ i ∈ range 827, ∑ r ∈ range 828, signedH v u a r (i+1)

def sides (v u a : ℤ) (i j : ℕ) : ℤ :=
  if i < j then posH v u a (j+1) (i+1) - posH v u a (i+1) (j+1) else 0

theorem pair_eq (v u a : ℤ) :
    deficit v u a =
    (∑ i ∈ range 827, ∑ j ∈ range 827, sides v u a i j) -
    ∑ i ∈ range 827, posH v u a 0 (i+1) := by
  let F := fun i j : ℕ => if i < j then posH v u a (j+1) (i+1) else 0
  let G := fun i j : ℕ => if j < i then posH v u a (j+1) (i+1) else 0
  have hrow (i : ℕ) : ∑ r ∈ range 828, signedH v u a r (i+1) =
      (∑ j ∈ range 827, F i j) - (∑ j ∈ range 827, G i j) - posH v u a 0 (i+1) := by
    rw [show 828 = 827+1 from rfl, sum_range_succ']
    simp only [signedH,Nat.succ_lt_succ_iff,Nat.not_lt_zero,Nat.zero_lt_succ,
      if_true,if_false,zero_sub,sum_sub_distrib]
    exact (sub_eq_add_neg _ _).symm
  have he (i j : ℕ) : sides v u a i j = F i j - G j i := by
    unfold sides F G
    split <;> simp
  unfold deficit
  simp_rw [hrow,he,sum_sub_distrib]
  rw [sum_comm (s:=range 827) (t:=range 827) (f:=fun i j => G i j)]

private theorem rect_sum {n : ℕ} (f : ℕ → ℕ → ℤ) (hf : ∀ j, f j j = 0) :
    (∑ i ∈ range n, ∑ r ∈ range (n+1), f r (i+1)) = ∑ i : Datum n, f (p i) (c i) := by
  let F := fun x : ℕ × ℕ => f x.2 (x.1+1)
  let grid := range n ×ˢ range (n+1)
  let off := grid.filter (fun x => x.2 ≠ x.1 + 1)
  have hx : (∑ i ∈ range n, ∑ r ∈ range (n+1), f r (i+1)) = ∑ x ∈ off, F x := by
    have h : (∑ x ∈ off, F x) = ∑ x ∈ grid, F x := by
      apply sum_subset (filter_subset ..)
      intro y hy ho
      have he : y.2 = y.1+1 := not_not.mp fun h => ho (mem_filter.mpr ⟨hy,h⟩)
      simp only [F,he,hf]
    rw [h]
    unfold grid
    rw [sum_product]
  rw [hx]
  symm
  apply sum_bij (fun i _ => (c i - 1, p i))
  · intro i _
    obtain ⟨h1,h2,h3,h4,_⟩ := encoded i
    simp only [off,grid,mem_filter,mem_product,mem_range]
    omega
  · intro i _ j _ he
    obtain ⟨h1,h2,h3,h4,_⟩ := encoded i
    have hj := (encoded j).2.1
    simp only [Prod.mk.injEq] at he
    exact (encoding_bijective _ _ h1 h2 h3 h4).unique ⟨rfl,rfl⟩ ⟨he.2.symm,by omega⟩
  · rintro ⟨i,j⟩ hh
    simp only [off,grid,mem_filter,mem_product,mem_range] at hh
    obtain ⟨x,hp,hc⟩ := (encoding_bijective (L:=n) j (i+1) (by omega)
      (by omega) (by omega) hh.2).exists
    refine ⟨x,mem_univ _,?_⟩
    rw [hp,hc];rfl
  · intro i _
    have hg := (encoded i).2.1
    simp only [F,show c i - 1 + 1 = c i from by omega]

theorem from_charge {U : Hidden} (P : Primitive U) :
    deficit (P.z - 827*P.a) (P.sign*P.b) P.a =
      -(∑ i : Site, chargeTerm P i) := by
  unfold deficit
  have h0 (j : ℕ) : signedH (P.z-827*P.a) (P.sign*P.b) P.a j j = 0 := by simp [signedH]
  rw [rect_sum (n:=827) _ h0,←sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  have hh : posH (P.z-827*P.a) (P.sign*P.b) P.a (p i) (c i) = max (height P i) 0 := by
    unfold posH height
    apply congrArg (fun a : ℤ => max a 0)
    ring
  simp only [signedH,hh,chargeTerm,labelZ]
  rcases lt_or_gt_of_ne (encoded i).2.2.2.1 with h|h <;> simp [h,h.not_gt]

theorem slope_upper (v u a : ℤ) (hs : 0 ≤ a+u) (i j : ℕ) :
    sides v u a i j ≤ (a+u) * (↑(j-i) : ℤ) := by
  by_cases h : i < j
  · rw [sides,if_pos h,Nat.cast_sub h.le]
    have hh : 0 ≤ (a+u) * ((j:ℤ)-i) :=
      mul_nonneg hs (sub_nonneg.mpr (by exact_mod_cast h.le))
    simp only [posH,Nat.cast_add,Nat.cast_one]
    rw [sub_le_iff_le_add]
    apply max_le
    · apply le_trans _ (add_le_add_left (le_max_left _ _) _)
      exact le_of_eq (by ring)
    · exact add_nonneg hh (le_max_right _ _)
  · simp [sides,h,Nat.sub_eq_zero_of_le (le_of_not_gt h)]

private theorem halfGap (i n : ℕ) :
    2*(∑ j ∈ range n, (↑(j-i) : ℤ)) = (↑(n-i) : ℤ)*((↑(n-i) : ℤ)-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,mul_add,ih]
    by_cases h : i ≤ n
    · rw [Nat.cast_sub h,Nat.cast_sub (h.trans (Nat.le_succ _))]
      push_cast;ring
    · rw [Nat.sub_eq_zero_of_le (by omega : n+1 ≤ i),Nat.sub_eq_zero_of_le (by omega : n ≤ i)]
      norm_num

private theorem totalGap (n : ℕ) :
    6*(∑ i ∈ range n, ∑ j ∈ range n, (↑(j-i) : ℤ)) = (n:ℤ)^3-n := by
  have he : 2*(∑ i ∈ range n, ∑ j ∈ range n, (↑(j-i) : ℤ)) =
      ∑ i ∈ range n, ((i:ℤ)+1)*i := by
    rw [mul_sum,←sum_range_reflect (fun i => ((i:ℤ)+1)*i) n]
    refine sum_congr rfl ?_
    intro i hi
    have hle := mem_range.mp hi
    rw [halfGap,Nat.cast_sub hle.le,Nat.cast_sub (show i ≤ n-1 by omega),
      Nat.cast_sub (show 1 ≤ n by omega),Nat.cast_one]
    ring
  have hg (l : ℕ) : 3*(∑ i ∈ range l, ((i:ℤ)+1)*i) = (l:ℤ)^3-l := by
    induction l with
    | zero => simp
    | succ k ih => rw [sum_range_succ,mul_add,ih];push_cast;ring
  linarith only [he,hg n]

theorem deficit_upper (v u a : ℤ) (hs : 0 ≤ a+u) :
    deficit v u a ≤ 94268076*(a+u) := by
  rw [pair_eq]
  apply le_trans (sub_le_self _ (sum_nonneg fun i _ => le_max_right _ _))
  have hs' : (∑ i ∈ range 827, ∑ j ∈ range 827, (↑(j-i) : ℤ)) = 94268076 := by
    have h := totalGap 827
    norm_num only [Nat.cast_ofNat] at h
    linarith only [h]
  rw [←hs',mul_comm _ (a+u),mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_sum]
  exact sum_le_sum fun j _ => slope_upper _ _ _ hs i j

#print axioms pair_eq
#print axioms from_charge
#print axioms deficit_upper
end MAIS.CoinLine.ParityIsolation.Select

namespace MAIS.CoinLine.ParityIsolation.Select
open Finset
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed
set_option maxRecDepth 4096

theorem tie_spread {U : Hidden} (P : Primitive U)
    (htie : ∃ i j : Site, i ≠ j ∧ g U i = 0 ∧ g U j = 0) :
    ∃ i : Site, height P i = 0 ∧ c i + P.b ≤ 827 := by
  obtain ⟨i,j,hne,hi,hj⟩ := htie
  have hprice : U.2.1 ≠ 0 := by
    rw [P.rep]
    have hs : (P.sign:ℝ) ≠ 0 := by rcases P.sign_spec with hh|hh <;> norm_num [hh]
    have hb := P.b_pos
    exact mul_ne_zero (mul_ne_zero P.lambda_pos.ne' hs) (by positivity)
  have hd := different_coin hprice hne hi hj
  have H (t : Site) (h : g U t = 0) : height P t = 0 := by
    rw [height_cast P] at h
    exact_mod_cast ((mul_eq_zero.mp h).resolve_left P.lambda_pos.ne')
  obtain ⟨i,j,hij,hi,hj⟩ : ∃ i j : Site, c i < c j ∧ height P i = 0 ∧ height P j = 0 := by
    rcases lt_or_gt_of_ne hd with h|h
    · exact ⟨i,j,h,H i hi,H j hj⟩
    · exact ⟨j,i,h,H j hj,H i hi⟩
  refine ⟨i,hi,?_⟩
  have hdvd : (P.b : ℤ) ∣ (P.a:ℤ)*((c j:ℤ)-c i) := by
    refine ⟨P.sign*((p j:ℤ)-p i),?_⟩
    unfold height at hi hj
    linear_combination hi-hj
  have hnat : P.b ∣ P.a * (c j - c i) := by
    have hx : (P.b:ℤ) ∣ ↑(P.a * (c j-c i)) := by
      rw [Nat.cast_mul,Nat.cast_sub hij.le]
      exact hdvd
    exact_mod_cast hx
  have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hij)
    (P.coprime.symm.dvd_of_dvd_mul_left hnat)
  have hmax : c j ≤ 827 := (encoded j).2.2.1
  omega

theorem slope_restriction {U : Hidden} (P : Primitive U)
    (htie : ∃ i j : Site, i ≠ j ∧ g U i = 0 ∧ g U j = 0)
    {n : ℕ} {μ : ℤ} (hμ : 0 < μ) (hz : P.z = intercept P n μ) : P.a + n ≤ 827 := by
  obtain ⟨i,h0,hb⟩ := tie_spread P htie
  have hcb : (P.b:ℤ) ≤ 827-c i := by omega
  have hpb : (p i:ℤ) ≤ 827 := by have hp : p i ≤ 827 := (encoded i).1; omega
  have hpa : (0:ℤ) ≤ p i := by omega
  have hB : 0 < (P.b:ℤ) := by exact_mod_cast P.b_pos
  have hmul := mul_le_mul_of_nonneg_left hcb (Int.natCast_nonneg P.a)
  have hres : ((P.a:ℤ)+n)*P.b < 828*P.b := by
    unfold height at h0
    rw [hz,intercept] at h0
    rcases P.sign_spec with h|h
    · rw [if_pos h,h,one_mul] at h0
      unfold L at h0
      push_cast at h0
      nlinarith only [hmul,h0,hμ,hB,mul_nonneg hB.le hpa]
    · rw [if_neg (by omega),h,neg_one_mul] at h0
      unfold L at h0
      push_cast at h0
      nlinarith only [hmul,h0,hμ,mul_le_mul_of_nonneg_left hpb hB.le]
  have := lt_of_mul_lt_mul_right hres hB.le
  omega

theorem top_choices {a b n : ℕ} {μ m u : ℤ}
    (hn : 0 < n) (hh : a+n ≤ 827) (hb : b ≤ 827) (hp : 0 < b)
    (hμ : 0 < μ) (hμb : μ ≤ b)
    (htop : (n:ℤ)*(((n:ℤ)-1)*b+2*μ) = 2*m*308947)
    (hu : u ≤ b) (hD : 762055129*m ≤ 94268076*((a:ℤ)+u)) :
    n = 227 ∨ n = 454 ∨ n = 681 := by
  let F := ((n:ℤ)-1)*b+2*μ
  have hF : 0 < F := add_pos_of_nonneg_of_pos
    (mul_nonneg (by omega) (Int.natCast_nonneg b)) (by omega)
  have htop' : n*F.toNat = 2*m.toNat*308947 := by
    have hm : 0 < m := by
      have hn' : (0:ℤ) < n := by omega
      have hz : 0 < (n:ℤ)*F := mul_pos hn' hF
      rw [show (n:ℤ)*F = 2*m*308947 from htop] at hz
      omega
    have h : (↑(n*F.toNat):ℤ) = ↑(2*m.toNat*308947) := by
      push_cast
      rw [Int.toNat_of_nonneg hF.le,Int.toNat_of_nonneg hm.le]
      exact htop
    exact_mod_cast h
  by_cases hc : 227 ∣ n
  · obtain ⟨k,hk⟩ := hc; omega
  have h13 : Nat.Prime 1361 := by norm_num
  have h2 : Nat.Prime 227 := by norm_num
  have hd : 308947 ∣ n*F.toNat := ⟨2*m.toNat, by rw [htop',mul_comm _ 308947]⟩
  have h13' := h13.dvd_mul.mp (dvd_trans (by norm_num : 1361 ∣ 308947) hd)
  have hn13 : ¬1361 ∣ n := fun h => by have := Nat.le_of_dvd hn h;omega
  have hd' := (show Nat.Coprime 227 1361 by decide).mul_dvd_of_dvd_of_dvd
    ((h2.dvd_mul.mp (dvd_trans (by norm_num : 227 ∣ 308947) hd)).resolve_left hc)
    (h13'.resolve_left hn13)
  have hf : 308947 ≤ F.toNat := Nat.le_of_dvd (by omega) hd'
  have hbg : 373 ≤ n := by
    by_contra! h
    have hnb := mul_le_mul (by omega : (n:ℤ)-1 ≤ 371) (by omega : (b:ℤ) ≤ 827)
      (Int.natCast_nonneg b) (by norm_num)
    dsimp only [F] at hf hF
    omega
  have hm : 373 * 308947 ≤ n * F.toNat := Nat.mul_le_mul hbg hf
  omega

#print axioms tie_spread
#print axioms slope_restriction
#print axioms top_choices
end MAIS.CoinLine.ParityIsolation.Select
