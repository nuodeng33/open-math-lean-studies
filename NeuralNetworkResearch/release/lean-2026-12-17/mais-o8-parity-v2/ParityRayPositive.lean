import ParityRayStrip
namespace MAIS.CoinLine.ParityIsolation.Select
open Finset
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed
set_option maxRecDepth 4096
set_option maxHeartbeats 700000

/-! Positive-price orientation at top length 227.
There is exactly one slope after scaling, namely (a,b)=(5m,12m). -/

theorem exact_charge {m : ℤ} (hm : 0 < m) :
    deficit (-7195*m) (12*m) (5*m) = 762055129*m := by
  have h := trial
  rw [←fast_ok _ _ _ _ (by decide)] at h
  norm_num at h
  have hx : deficit (-7195) 12 5 = 762055129 := by omega
  rw [mul_comm (-7195),mul_comm 12,mul_comm 5,scale_deficit _ _ _ _ hm.le,hx,mul_comm]

private theorem positive227_aux {a d m : ℤ}
    (hm : 17 ≤ m) (hd : 113*|d| ≤ 7*m) (hd' : |d| ≤ 4) (hne : d ≠ 0)
    (ha : 0 ≤ a)
    (he : deficit (-7195*m-713*d) (12*m+d) a = 762055129*m) : False := by
  have hc : ∀ t : ℤ, 0 ≤ t → cone (-7195*m-713*d) (12*m+d) t := by 
    rw [abs_le] at hd'
    have had := le_abs_self d
    intro t ht; unfold cone;omega
  have h0 := linearization m d 0 hm hd (by norm_num)
  rw [abs_le] at h0
  norm_num only [abs_zero,mul_zero,add_zero] at h0
  rcases lt_or_gt_of_ne hne with hd0|hd0
  · have hn := linearization m d (-1) hm hd (by norm_num)
    rw [abs_le,abs_of_neg hd0] at hn
    rw [abs_of_neg hd0] at h0 hd'
    norm_num only [abs_neg,abs_one] at hn
    have hl := compare (a:=5*m+(-1)) (hc a ha) (by rw [he];omega)
    have hu := compare (a:=a) (hc (5*m) (by omega)) (by rw [he];omega)
    omega
  · have hn := linearization m d 1 hm hd (by norm_num)
    rw [abs_le,abs_of_pos hd0] at hn
    rw [abs_of_pos hd0] at h0 hd'
    norm_num only [abs_one] at hn
    have hl := compare (a:=5*m) (hc a ha) (by rw [he];omega)
    have hu := compare (a:=a) (hc (5*m+1) (by omega)) (by rw [he];omega)
    omega

theorem pos227 {a b μ m : ℤ} (hm : 0 < m) (hμ : 0 < μ) (hμb : μ ≤ b)
    (hμm : μ = 1361*m-113*b) (hd : -4 ≤ b-12*m) (hd' : b-12*m ≤ 3)
    (ha : 0 ≤ a) (he : deficit (μ-600*b) b a = 762055129*m) :
    b=12*m ∧ a=5*m := by
  by_cases h : b = 12*m
  · rw [show μ-600*b = -7195*m by omega,h] at he
    refine ⟨h,?_⟩
    rcases lt_trichotomy a (5*m) with h1|h1|h1
    · have hx := strict_deficit (v:=-7195*m) (u:=12*m) (by unfold cone;omega) h1
      rw [he,exact_charge hm] at hx;omega
    · exact h1
    · have hx := strict_deficit (v:=-7195*m) (u:=12*m) (by unfold cone;omega) h1
      rw [he,exact_charge hm] at hx;omega
  exfalso
  refine positive227_aux (a:=a) (d:=b-12*m) (m:=m) (by omega) ?_
    (by rw [abs_le];omega) (by omega) ha ?_
  · rcases le_total b (12*m) with h|h
    · rw [abs_of_nonpos (by omega : b-12*m≤0)];omega
    · rw [abs_of_nonneg (by omega : 0≤b-12*m)];omega
  · rw [show -7195*m-713*(b-12*m) = μ-600*b by omega,show 12*m+(b-12*m)=b by omega]
    exact he

#print axioms pos227
end MAIS.CoinLine.ParityIsolation.Select
