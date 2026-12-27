module

public import LogRank.SparsePrice

/-! One density improvement with its binary area cost. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SparsePhase

open LogRank.Positive Finset
variable {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool}
    {b : Bool} {B d R : ℕ}

def charge (B : ℕ) := 2*trials B+3

theorem step [Nonempty X] [Nonempty Y] (h : SparseAt f b d)
    (hr : (bitMatrix f).rank ≤ R) (hd : 0 < d) (hB : 64*(R+1) ≤ d*B^2) :
    ∃ (U : Finset X) (V : Finset Y),
      Fintype.card X*Fintype.card Y ≤ 2^charge B*(U.card*V.card) ∧
      SparseAt (block f U V) b (4*d) := by
  have hp : 0 < B := by
    by_contra! hn
    have : B=0 := by omega
    simp [this] at hB
  obtain ⟨A,D,hA,hc⟩ := cost_piece h hr hd hB
  let g := block f A D
  have ht := (floor_price h hd A D hA).trans (mul_le_mul_of_nonneg_left
    (fall g b hp d) (by norm_num))
  obtain ⟨S,T,he⟩ := (hc.power (by norm_num) (trials B)).extract (score g (8*d) b)
  have hm := ht.trans (mul_le_mul_of_nonneg_left he (by norm_num))
  rw [score_total,← mul_assoc,show (8:ℝ)*4^trials B=2^charge B by
    rw [charge,pow_add,pow_mul]; norm_num; ring] at hm
  have hh : 0 ≤ (S.card:ℝ)*T.card-(8*d:ℕ)*(misses g S T b:ℝ) :=
    nonneg_of_mul_nonneg_right ((area_pos X Y).le.trans hm) (by positivity)
  have he' : 8*d*misses g S T b ≤ S.card*T.card := by exact_mod_cast sub_nonneg.mp hh
  have hu := hm.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity))
  unfold area at hu
  refine ⟨ambient S,ambient T,?_,?_⟩
  · rw [stable_ambient_card,stable_ambient_card]
    exact_mod_cast hu
  rw [SparseAt,count_inside,SignTest.miss_ambient,Fintype.card_coe,Fintype.card_coe,
    stable_ambient_card,stable_ambient_card,← Nat.mul_assoc]
  exact he'

end LogRank.SparsePhase
