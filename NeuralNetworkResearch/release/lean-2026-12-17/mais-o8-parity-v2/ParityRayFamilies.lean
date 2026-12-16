import ParityRayDeficit

/-! Every genuine two-tie endpoint has one of just three possible lengths
at the top. The integer inequalities also compress the two orientations
into narrow one-dimensional families. -/
namespace MAIS.CoinLine.ParityIsolation.Select
open Finset
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed
set_option maxRecDepth 4096
set_option maxHeartbeats 700000

def families (σ b n μ m : ℤ) : Prop :=
  (n = 227 ∧ μ = 1361*m-113*b ∧
    ((σ = 1 ∧ m ≤ 69 ∧ -4 ≤ b-12*m ∧ b-12*m ≤ 3) ∨
     (σ = -1 ∧ m ≤ 29 ∧ -1 ≤ b-12*m ∧ b-12*m ≤ 1))) ∨
  (n = 454 ∧ b = 3*m ∧ μ = m ∧
    ((σ = 1 ∧ m ≤ 73) ∨ (σ = -1 ∧ m ≤ 33))) ∨
  (n = 681 ∧ 3*b = 4*m ∧ 3*μ=m ∧
    ((σ = 1 ∧ m ≤ 21) ∨ (σ = -1 ∧ m ≤ 15)))

private theorem arithmetic {a b n μ m σ : ℤ}
    (H : n = 227 ∨ n = 454 ∨ n = 681) (hs : a+n ≤ 827) (hb : b ≤ 827)
    (hμ : 0 < μ) (hμb : μ ≤ b)
    (ht : n*((n-1)*b+2*μ) = 2*m*308947) (hσ : σ = 1 ∨ σ = -1)
    (hd : 762055129*m ≤ 94268076*(a+σ*b)) : families σ b n μ m := by
  unfold families
  rcases H with rfl|rfl|rfl <;> rcases hσ with rfl|rfl <;> norm_num at ht hd ⊢
  · have h : m < 70 := by linarith
    have hl : -5 < b-12*m := by linarith
    have hu : b-12*m < 4 := by linarith
    have he : μ = 1361*m-113*b := by linarith
    clear ht hd
    omega
  · have h : m < 30 := by linarith
    have hl : -2 < b-12*m := by linarith
    have hu : b-12*m < 2 := by linarith
    have he : μ = 1361*m-113*b := by linarith
    clear ht hd
    omega
  · have h : m < 74 := by linarith
    have hl : -1 < b-3*m := by linarith
    have hu : b-3*m < 1 := by linarith
    have hb' : b = 3*m := by clear ht hd;omega
    have he : μ = m := by linarith
    clear ht hd
    omega
  · have h : m < 34 := by linarith
    have hl : -1 < b-3*m := by linarith
    have hu : b-3*m < 1 := by linarith
    have hb' : b = 3*m := by clear ht hd;omega
    have he : μ = m := by linarith
    clear ht hd
    omega
  · have h : m < 22 := by linarith
    have hl : -1 < 3*b-4*m := by linarith
    have hu : 3*b-4*m < 1 := by linarith
    have hb' : 3*b = 4*m := by clear ht hd;omega
    have he : 3*μ = m := by linarith
    clear ht hd
    omega
  · have h : m < 16 := by linarith
    have hl : -1 < 3*b-4*m := by linarith
    have hu : 3*b-4*m < 1 := by linarith
    have hb' : 3*b = 4*m := by clear ht hd;omega
    have he : 3*μ = m := by linarith
    clear ht hd
    omega

theorem classify {U : Hidden} (P : Primitive U)
    (htie : ∃ i j : Site, i ≠ j ∧ g U i = 0 ∧ g U j = 0)
    {n : ℕ} {μ m : ℤ} (hn : 0 < n) (hμ : 0 < μ) (hμb : μ ≤ P.b)
    (htop : (n:ℤ)*(((n:ℤ)-1)*P.b+2*μ) = 2*m*308947)
    (hC : (∑ i : Site, chargeTerm P i) = -762055129*m)
    (hz : P.z = intercept P n μ) :
    families P.sign P.b n μ m ∧ P.a+n ≤ 827 ∧
    deficit (P.z-827*P.a) (P.sign*P.b) P.a = 762055129*m := by
  have hs := slope_restriction P htie hμ hz
  have hd : deficit (P.z-827*P.a) (P.sign*P.b) P.a = 762055129*m := by
    rw [from_charge,hC];ring
  refine ⟨?_,hs,hd⟩
  have hb : P.b ≤ 827 := P.b_bound
  have hp := P.b_pos
  have hu : P.sign*(P.b:ℤ) ≤ P.b ∧ 0 ≤ (P.a:ℤ)+P.sign*P.b := by
    rcases P.sign_spec with h|h
    · rw [h,one_mul];omega
    · have hf := P.falling h
      rw [h,neg_one_mul];omega
  have hD := deficit_upper (P.z-827*P.a) _ _ hu.2
  rw [hd] at hD
  have hc := top_choices hn hs hb hp hμ hμb htop hu.1 hD
  exact arithmetic (by omega) (by omega) (by omega) hμ hμb htop P.sign_spec hD

theorem original_families {η : ℝ} {S : State} {U : Hidden}
    (h : VisibleEnd η S U) (hE : energy (unpack S) ≤ 47/η)
    (htie : ∃ i j : Site, i ≠ j ∧ g U i = 0 ∧ g U j = 0) :
    ∃ (P : Primitive U) (n : ℕ) (μ m : ℤ),
      0 < μ ∧ μ ≤ P.b ∧ 0 < m ∧ P.z = intercept P n μ ∧
      families P.sign P.b n μ m ∧ P.a+n ≤ 827 ∧
      deficit (P.z-827*P.a) (P.sign*P.b) P.a = 762055129*m := by
  obtain ⟨P,n,μ,m,hn,_,hμ,hμb,hm,htop,hC,hz⟩ := original_visible_top_tuples h hE htie
  exact ⟨P,n,μ,m,hμ,hμb,hm,hz,classify P htie hn hμ hμb htop hC hz⟩

#print axioms original_families

end MAIS.CoinLine.ParityIsolation.Select
