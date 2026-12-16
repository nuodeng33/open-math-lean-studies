import ParityHistMesh
/-! B.5/B.6 counting by a generating function. An unmarked time gets
weight r>1, each marked time gets weight one. No count is asymptotic. -/
noncomputable section
namespace MAIS.CoinLine.Parity.History
open Set Metric Finset Filter
open scoped Classical Topology
variable {ι : Type} [Fintype ι] {n k N J : ℕ} {E r : ℝ}


def costLetter (r : ℝ) (u : Option ι) : ℝ := if u = none then r else 1

def marks (w : Fin n → Option ι) : Finset (Fin n) :=
  univ.filter (fun i => w i ≠ none)

theorem code_identity (r : ℝ) (w : Fin n → Option ι) :
    r^(marks w).card * (∏ i, costLetter r (w i)) = r^n := by
  have h : r^(marks w).card = ∏ i, (if w i ≠ none then r else 1) := by
    simp only [marks,← prod_filter,prod_const]
  rw [h,←prod_mul_distrib]
  have he (i : Fin n) : (if w i ≠ none then r else 1)*costLetter r (w i)=r := by
    unfold costLetter
    by_cases hi : w i = none <;> simp [hi]
  simp only [he,prod_const,card_univ,Fintype.card_fin]

theorem all_codes (ι : Type) [Fintype ι] (r : ℝ) (n : ℕ) :
    (∑ w : Fin n → Option ι, ∏ i, costLetter r (w i)) = (r+Fintype.card ι)^n := by
  have h := Fintype.prod_sum (fun (_ : Fin n) (a : Option ι) => costLetter r a)
  rw [←h]
  simp [Fintype.sum_option,costLetter]

theorem few_codes (hr : 1 ≤ r) (S : Finset (Fin n → ι))
    (f : (Fin n → ι) → Fin n → Option ι) (hf : Set.InjOn f S)
    (h : ∀ w ∈ S, (marks (f w)).card ≤ J) :
    (S.card : ℝ) * r^n ≤ r^J * (r+Fintype.card ι)^n := by
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  have hp (w : Fin n → Option ι) : 0 ≤ ∏ i, costLetter r (w i) := by
    apply prod_nonneg
    intro i _
    unfold costLetter
    split <;> positivity
  rw [←all_codes]
  calc
    _ = ∑ w ∈ S, r^n := by simp
    _ ≤ ∑ w ∈ S, r^J * ∏ i, costLetter r (f w i) := by
      apply sum_le_sum
      intro w hw
      exact (code_identity r (f w)).symm.trans_le
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr (h w hw)) (hp _))
    _ = r^J * ∑ w ∈ S.image f, ∏ i, costLetter r (w i) := by
      rw [←mul_sum,sum_image hf]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
      (subset_univ _) (fun i _ _ => hp i)) (pow_nonneg hr0 _)

theorem choose_sparse_code (hE : 1 < E) (A : ℕ) (B : ℕ → ℕ) (F : ℕ) :
    ∃ r : ℝ, ∃ k N : ℕ, 1 ≤ r ∧ 0 < k ∧ 0 < N ∧ 49 ≤ E^(k*N) ∧
       r^(B k+F*N)*(r+A)^(k*N) ≤ E^(k*N)*r^(k*N) := by
  let r : ℝ := 1 + (A:ℝ)/(E-1)
  have hD : 0 < E-1 := sub_pos.mpr hE
  have hE0 : 0<E := by linarith
  have hr : 1≤r := le_add_of_nonneg_right (by positivity)
  have hr0 : 0<r := zero_lt_one.trans_le hr
  let t := E*r/(r+A)
  have ht : 1<t := by
    unfold t
    rw [one_lt_div (by positivity)]
    have h₁ : r*(E-1)=E-1+A := by unfold r; field_simp
    linarith
  obtain ⟨k,hk⟩ : ∃ k : ℕ, r^F<t^k := pow_unbounded_of_one_lt _ ht
  have hk' : 0<k := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,pow_zero] at hk
    exact not_lt.mpr (one_le_pow₀ hr) hk
  have ht' : 1<t^k/r^F := (one_lt_div (by positivity)).mpr hk
  obtain ⟨N₀,hN₀⟩ := pow_unbounded_of_one_lt (r^(B k)) ht'
  obtain ⟨N₁,hN₁⟩ := pow_unbounded_of_one_lt 49 hE
  let N := N₀+N₁+1
  have h1 : 49 ≤ E^(k*N) := by
    have hn : N₁ ≤ k*N := (show N₁≤N by unfold N;omega).trans
      (Nat.le_mul_of_pos_left N hk')
    exact hN₁.le.trans (pow_le_pow_right₀ hE.le hn)
  have h2 : r^(B k) ≤ (t^k/r^F)^N :=
    hN₀.le.trans (pow_le_pow_right₀ ht'.le (by unfold N;omega))
  refine ⟨r,k,N,hr,hk',by unfold N;omega,h1,?_⟩
  rw [div_pow,le_div_iff₀ (by positivity),←pow_mul,←pow_mul,←pow_add] at h2
  unfold t at h2
  rwa [div_pow,le_div_iff₀ (by positivity),mul_pow E] at h2

#print axioms few_codes
#print axioms choose_sparse_code

end MAIS.CoinLine.Parity.History
