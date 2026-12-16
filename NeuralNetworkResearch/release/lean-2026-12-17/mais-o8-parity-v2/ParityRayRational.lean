import ParityRayFast

/-! Five homogeneous families closed using adjacent Farey fractions. -/
namespace MAIS.CoinLine.ParityIsolation.Select
open Finset
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed
set_option maxRecDepth 4096
set_option maxHeartbeats 700000

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

theorem compare {v u a y : ℤ} (hc : cone v u y) 
    (h : deficit v u a < deficit v u y) : a < y := by
  rcases lt_trichotomy a y with h'|h'|h'
  · exact h'
  · exact False.elim ((ne_of_lt h) (h' ▸ rfl))
  · exact False.elim (not_lt_of_ge (strict_deficit hc h').le h)

private theorem rat_squeeze {v u a m l p r q t : ℤ}
    (hm : 0 < m) (hp : 0 < p) (hq : 0 < q)
    (hdet : r*p-l*q=1) (hb : m < p+q)
    (hc : cone (p*(m*v)) (p*(m*u)) (p*a))
    (hr : cone (m*(q*v)) (m*(q*u)) (m*r))
    (hlow : deficit (p*v) (p*u) l < t*p)
    (hhigh : t*q < deficit (q*v) (q*u) r)
    (he : deficit (m*v) (m*u) a = t*m) : False := by
  have hs : l*m < p*a := by
    rw [mul_comm l]
    apply compare hc
    rw [scale_deficit _ _ _ p hp.le,he,mul_left_comm p m v,
      mul_left_comm p m u,scale_deficit _ _ _ m hm.le]
    linarith only [mul_lt_mul_of_pos_left hlow hm]
  have hu : q*a < r*m := by
    rw [mul_comm r]
    apply compare hr
    rw [scale_deficit _ _ _ m hm.le,mul_left_comm m q v,
      mul_left_comm m q u,scale_deficit _ _ _ q hq.le,he]
    linarith only [mul_lt_mul_of_pos_left hhigh hm]
  have h1 : 1 ≤ p*a-l*m := by omega
  have h2 : 1 ≤ r*m-q*a := by omega
  linarith only [mul_le_mul_of_nonneg_left h1 hq.le,
    mul_le_mul_of_nonneg_left h2 hp.le,congrArg (· * m) hdet,hb]

theorem elimB227 {a m : ℤ} (hm : 0 < m) (hm' : m ≤ 29) (ha : 0 ≤ a)
    (hu : 0 ≤ a + m*(-12))
    (he : deficit (m*(2717)) (m*(-12)) a = 762055129*m) : False := by
  refine rat_squeeze (l:=209) (p:=10) (r:=439) (q:=21) hm (by norm_num)
    (by norm_num) (by norm_num) (by omega) ?_ ?_ ?_ ?_ he
  · unfold cone; omega
  · unfold cone; omega
  · have h₁ : fast false 27170 120 209 < 2*762055129*10 := by decide +kernel
    rw [←fast_ok _ _ _ _ (by decide)] at h₁
    norm_num at h₁ ⊢
    linarith only [h₁]
  · have h₂ : 2*762055129*21 < fast false 57057 252 439 := by decide +kernel
    rw [←fast_ok _ _ _ _ (by decide)] at h₂
    norm_num at h₂ ⊢
    linarith only [h₂]

#print axioms elimB227


theorem elimC454 {a m : ℤ} (hm : 0 < m) (hm' : m ≤ 73) (ha : 0 ≤ a)
    (hu : 0 ≤ a + m*(3))
    (he : deficit (m*(-1118)) (m*(3)) a = 762055129*m) : False := by
  refine rat_squeeze (l:=21) (p:=4) (r:=373) (q:=71) hm (by norm_num)
    (by norm_num) (by norm_num) (by omega) ?_ ?_ ?_ ?_ he
  · unfold cone; omega
  · unfold cone; omega
  · have h₁ : fast true 5452 12 21 < 2*762055129*4 := by decide +kernel
    rw [←fast_ok _ _ _ _ (by decide)] at h₁
    norm_num at h₁ ⊢
    linarith only [h₁]
  · have h₂ : 2*762055129*71 < fast true 96773 213 373 := by decide +kernel
    rw [←fast_ok _ _ _ _ (by decide)] at h₂
    norm_num at h₂ ⊢
    linarith only [h₂]

#print axioms elimC454


theorem elimB454 {a m : ℤ} (hm : 0 < m) (hm' : m ≤ 33) (ha : 0 ≤ a)
    (hu : 0 ≤ a + m*(-3))
    (he : deficit (m*(1360)) (m*(-3)) a = 762055129*m) : False := by
  refine rat_squeeze (l:=313) (p:=28) (r:=123) (q:=11) hm (by norm_num)
    (by norm_num) (by norm_num) (by omega) ?_ ?_ ?_ ?_ he
  · unfold cone; omega
  · unfold cone; omega
  · have h₁ : fast false 38080 84 313 < 2*762055129*28 := by decide +kernel
    rw [←fast_ok _ _ _ _ (by decide)] at h₁
    norm_num at h₁ ⊢
    linarith only [h₁]
  · have h₂ : 2*762055129*11 < fast false 14960 33 123 := by decide +kernel
    rw [←fast_ok _ _ _ _ (by decide)] at h₂
    norm_num at h₂ ⊢
    linarith only [h₂]

#print axioms elimB454


theorem elimC681 {a m : ℤ} (hm : 0 < m) (hm' : m ≤ 7) (ha : 0 ≤ a)
    (hu : 0 ≤ a + m*(4))
    (he : deficit (m*(-583)) (m*(4)) a = 2286165387*m) : False := by
  refine rat_squeeze (l:=142) (p:=7) (r:=61) (q:=3) hm (by norm_num)
    (by norm_num) (by norm_num) (by omega) ?_ ?_ ?_ ?_ he
  · unfold cone; omega
  · unfold cone; omega
  · have h₁ : fast true 19075 28 142 < 2*2286165387*7 := by decide +kernel
    rw [←fast_ok _ _ _ _ (by decide)] at h₁
    norm_num at h₁ ⊢
    linarith only [h₁]
  · have h₂ : 2*2286165387*3 < fast true 8175 12 61 := by decide +kernel
    rw [←fast_ok _ _ _ _ (by decide)] at h₂
    norm_num at h₂ ⊢
    linarith only [h₂]

#print axioms elimC681


theorem elimB681 {a m : ℤ} (hm : 0 < m) (hm' : m ≤ 5) (ha : 0 ≤ a)
    (hu : 0 ≤ a + m*(-4))
    (he : deficit (m*(2721)) (m*(-4)) a = 2286165387*m) : False := by
  refine rat_squeeze (l:=85) (p:=3) (r:=142) (q:=5) hm (by norm_num)
    (by norm_num) (by norm_num) (by omega) ?_ ?_ ?_ ?_ he
  · unfold cone; omega
  · unfold cone; omega
  · have h₁ : fast false 8163 12 85 < 2*2286165387*3 := by decide +kernel
    rw [←fast_ok _ _ _ _ (by decide)] at h₁
    norm_num at h₁ ⊢
    linarith only [h₁]
  · have h₂ : 2*2286165387*5 < fast false 13605 20 142 := by decide +kernel
    rw [←fast_ok _ _ _ _ (by decide)] at h₂
    norm_num at h₂ ⊢
    linarith only [h₂]

#print axioms elimB681
end MAIS.CoinLine.ParityIsolation.Select
