import RankCompetition.TR05.Layered
import RankCompetition.TR05.Certified

/-!
At a multiple of one mode size the row criterion reaches the ordinary
dimension bound under a condition depending only on the shape.
For binary formats of order at least twelve this leaves at most the
largest dimension-allowed rank, and only when it is odd.
-/

set_option autoImplicit false
noncomputable section
open NLA.Statements.TR06 Finset
namespace RankCompetition.TR05

variable {d r q : ℕ} {n : Fin d → ℕ}

theorem layer_arithmetic {a h M : ℕ} (ha : 2 ≤ a)
    (hM : h * (h+1) * (h+a) < (a-1) * M) (hl : q * (h+a) ≤ M) :
    (q+h) * (h+1) < M := by
  have hx := Nat.mul_le_mul_right (h+1) hl
  suffices he : (q+h)*(h+1)*(h+a) < M*(h+a) from Nat.lt_of_mul_lt_mul_right he
  calc
    (q+h)*(h+1)*(h+a) = q*(h+a)*(h+1)+h*(h+1)*(h+a) := by ring
    _ < M*(h+1)+(a-1)*M := Nat.add_lt_add_of_le_of_lt hx hM
    _ = M*(h+a) := by rw [show h+a=h+1+(a-1) by omega];ring

theorem at_multiple (hd : 3 ≤ d) (hn : ∀ i, 2 ≤ n i) (hr : 2 ≤ r)
    (hg : GenericComplexIdentifiable n r) (j : Fin d)
    (hdiv : n j ∣ r)
    (hM : let T := ({j} : Finset (Fin d))ᶜ
          let h := ∑ i ∈ T, (n i - 1)
          h * (h+1) * (h+n j) < (n j-1) * ∏ i ∈ T, n i) :
    InfiniteMean n r ∧ FiniteAngularMean n r := by
  let S := ({j} : Finset (Fin d))
  let T := Sᶜ
  let h := ∑ i ∈ T, (n i - 1)
  let M := ∏ i ∈ T, n i
  have hj := hn j
  have he : 1 + ∑ i, (n i - 1) = h + n j := by
    have hz := sum_add_sum_compl S (fun i => n i - 1)
    rw [show ∑ i ∈ S, (n i - 1) = n j - 1 by simp [S]] at hz
    change n j - 1 + h = _ at hz
    omega
  have hprod : ∏ i, n i = n j * M := by
    simpa only [S,T,M,prod_singleton] using (prod_mul_prod_compl S n).symm
  obtain ⟨q,hq⟩ := hdiv
  have hk := ambient hd hn hr hg
  rw [he,hprod,hq,mul_assoc] at hk
  have hl : q * (h+n j) ≤ M := Nat.le_of_mul_le_mul_left hk (by omega)
  refine multi_grouped (q:=q) hd hn hr hg S (singleton_nonempty _)
    (by rw [card_compl,Fintype.card_fin]; simp [S];omega) (by simpa [S] using hj)
    (by simpa [S] using hq.le) (layer_arithmetic hj hM hl) ?_
  change r + q*h ≤ M
  rw [hq]
  exact le_trans (le_of_eq (by ring)) hl

theorem binary_growth (h : ℕ) (hh : 11 ≤ h) :
    h * (h+1) * (h+2) < 2^h := by
  induction h, hh using Nat.le_induction with
  | base => decide
  | succ h hh ih =>
    rw [pow_succ]
    calc
      (h+1)*(h+1+1)*(h+1+2) = (h+1)*(h+2)*(h+3) := by ring
      _ ≤ (h+1)*(h+2)*(2*h) := Nat.mul_le_mul_left _ (by omega)
      _ = h*(h+1)*(h+2)*2 := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_right ih (by decide)

theorem binary_layers (hd : 12 ≤ d) (hn : ∀ i, n i = 2) (hr : 2 ≤ r)
    (hg : GenericComplexIdentifiable n r)
    (hq : r ≤ 2*q) (hs : q * (d+1) ≤ 2^(d-1)) :
    InfiniteMean n r ∧ FiniteAngularMean n r := by
  let j : Fin d := ⟨0,by omega⟩
  let S := ({j} : Finset (Fin d))
  have h₂ : ∀ i, 2 ≤ n i := fun i => (hn i).ge
  have hc : (Sᶜ).card = d-1 := by rw [card_compl,Fintype.card_fin,card_singleton]
  have he : ∑ i ∈ Sᶜ, (n i - 1) = d-1 := by simp [hn,hc]
  have hm : ∏ i ∈ Sᶜ, n i = 2^(d-1) := by simp [hn,hc]
  refine multi_grouped (q:=q) (by omega) h₂ hr hg S (singleton_nonempty _) (by omega)
    (by simp [S,hn]) (by simpa [S,hn] using hq) ?_ ?_
  · rw [he,hm]
    apply layer_arithmetic (a:=2) le_rfl
    · simpa using binary_growth (d-1) (by omega)
    · rwa [show d - 1 + 2 = d+1 by omega]
  · rw [he,hm]
    exact le_trans (Nat.add_le_add_right hq (q*(d-1))) (by
      rw [show 2*q + q*(d-1) = q*(d-1+2) by ring,show d-1+2=d+1 by omega]
      exact hs)

theorem binary_except_odd_top (hd : 12 ≤ d) (hn : ∀ i, n i = 2) (hr : 2 ≤ r)
    (hg : GenericComplexIdentifiable n r) (h : Even r ∨ (r+1)*(d+1) ≤ 2^d) :
    InfiniteMean n r ∧ FiniteAngularMean n r := by
  have h₂ : ∀ i, 2 ≤ n i := fun i => (hn i).ge
  have ha := ambient (by omega) h₂ hr hg
  have hb : r * (d+1) ≤ 2^d := by simpa [hn,add_comm 1] using ha
  let q := (r+1)/2
  have he : 2*q*(d+1) ≤ 2^d := by
    rcases h with ⟨l,hl⟩|hl
    · rwa [show 2*q = r by unfold q;omega]
    · exact le_trans (Nat.mul_le_mul_right _ (by unfold q;omega)) hl
  rw [mul_assoc,show 2^d = 2*2^(d-1) from by rw [← pow_succ',Nat.sub_add_cancel (by omega)]] at he
  exact binary_layers (q:=q) hd hn hr hg (by unfold q;omega)
    (Nat.le_of_mul_le_mul_left he (by decide))

end RankCompetition.TR05
