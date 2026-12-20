module

public import MixedCoin
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Max

@[expose] public section

/-! The original critical Gram maximum and its invariant representation.
The auxiliary r is extended by zero off J. This lets the old lemmas use all
data as their index type, without assuming future masks remain pure. -/
noncomputable section
open MAIS.O8PureMask
namespace MAIS.CoinLine.Mixed
variable {L m : ℕ} {ε η s d : ℝ} {u : Hidden} {q : Row} {S : Net m}

def off (L : ℕ) (u : Hidden) : Prop := ∀ i : Datum L, g u i ≤ 0
def ratio (u : Hidden) (i k : Datum L) := g u i * g u k / ip (x i) (x k)

/-- d = A_c, i.e. positive root of the *attained* maximum over J × J. -/
structure Critical (L : ℕ) (u : Hidden) (d : ℝ) : Prop where
  pos : 0 < d
  bound : ∀ i ∈ live L u, ∀ k ∈ live L u, ratio u i k ≤ d^2
  hit : ∃ i ∈ live L u, ∃ k ∈ live L u, ratio u i k = d^2

theorem critical_exists (h : ¬off L u) : ∃ d, Critical L u d := by
  unfold off at h
  push_neg at h
  obtain ⟨i, hi⟩ := h
  have hw := mem_live.mpr hi
  have hn : (live L u ×ˢ live L u).Nonempty :=
    ⟨(i,i), Finset.mem_product.mpr ⟨hw,hw⟩⟩
  obtain ⟨⟨a,b⟩, hm, hb⟩ := Finset.exists_max_image _ (fun e => ratio u e.1 e.2) hn
  obtain ⟨ha,hb'⟩ := Finset.mem_product.mp hm
  have hp : 0 < ratio u a b := div_pos
    (mul_pos (mem_live.mp ha) (mem_live.mp hb')) (x_ip_pos _ _)
  refine ⟨Real.sqrt (ratio u a b), Real.sqrt_pos.mpr hp, ?_, ?_⟩
  · intro j hj k hk
    rw [Real.sq_sqrt hp.le]
    exact hb (j,k) (Finset.mem_product.mpr ⟨hj,hk⟩)
  · exact ⟨a,ha,b,hb',(Real.sq_sqrt hp.le).symm⟩

theorem Critical.unique {e : ℝ} (hd : Critical L u d) (he : Critical L u e) : d = e := by
  obtain ⟨i,hi,k,hk,h⟩ := hd.hit
  obtain ⟨a,ha,b,hb,h'⟩ := he.hit
  nlinarith only [hd.pos, he.pos, h, h', hd.bound a ha b hb, he.bound i hi k hk]

structure Pure (L : ℕ) (q : Row) (s d : ℝ) : Prop where
  crit : Critical L q.2 d
  same : ∀ i ∈ live L q.2, label i = s
  gap : 0 < -s * q.1 - d

def Basin (L : ℕ) (S : Net m) : Prop :=
  ∀ j, off L (S j).2 ∨ ∃ s d, Pure L (S j) s d

/-- Invariant data, fixed once per initially live row. -/
structure Shape (L : ℕ) where
  y : ℝ
  δ : ℝ
  r : Datum L → ℝ
  sign : y^2 = 1
  gap : 0 < δ
  nn : ∀ i, 0 ≤ r i
  pure : ∀ i, 0 < r i → label i = y
  gram : ∀ i k, r i * r k ≤ ip (x i) (x k)

def Tracks (P : Shape L) (q : Row) : Prop :=
  0 < -P.y * q.1 ∧ ∀ i, g q.2 i ≤ P.r i * (-P.y * q.1 - P.δ)

theorem Pure.to_tracks (h : Pure L q s d) :
    ∃ P : Shape L, P.δ = -s * q.1 - d ∧ Tracks P q := by
  have hd := h.crit.pos
  let r (i : Datum L) := max (g q.2 i) 0 / d
  have hsign : s ^ 2 = 1 := by
    obtain ⟨i,hi,_⟩ := h.crit.hit
    rw [← h.same i hi, label_sq]
  have hn (i : Datum L) : 0 ≤ r i := div_nonneg (le_max_right _ _) hd.le
  have hz (i : Datum L) (hi : i ∉ live L q.2) : r i = 0 := by
    have ha := not_lt.mp (mt mem_live.mpr hi)
    simp [r, max_eq_right ha]
  have hs (i : Datum L) (hi : 0 < r i) : label i = s := by
    apply h.same
    by_contra hnot
    rw [hz i hnot] at hi
    exact lt_irrefl _ hi
  have hg (i k : Datum L) : r i * r k ≤ ip (x i) (x k) := by
    by_cases hi : i ∈ live L q.2
    · by_cases hk : k ∈ live L q.2
      · have h₀ := (div_le_iff₀ (x_ip_pos i k)).mp (h.crit.bound i hi k hk)
        simp only [r, max_eq_left (mem_live.mp hi).le, max_eq_left (mem_live.mp hk).le,
          div_mul_div_comm]
        apply (div_le_iff₀ (mul_pos hd hd)).mpr
        linarith only [h₀]
      · rw [hz k hk, mul_zero]
        exact (x_ip_pos _ _).le
    · rw [hz i hi, zero_mul]
      exact (x_ip_pos _ _).le
  refine ⟨⟨s,-s * q.1 - d,r,hsign,h.gap,hn,hs,hg⟩,rfl,?_,?_⟩
  · dsimp; linarith only [hd,h.gap]
  · intro i
    change g q.2 i ≤ r i * (-s * q.1 - (-s * q.1 - d))
    rw [sub_sub_cancel, show r i * d = max (g q.2 i) 0 from div_mul_cancel₀ _ hd.ne']
    exact le_max_left _ _

variable {P : Shape L}

theorem Shape.bound (P : Shape L) (i : Datum L) : P.r i ≤ B L := by
  have hb : 0 ≤ B L := by unfold B; positivity
  nlinarith only [hb, (P.gram i i).trans (x_ip_upper i)]

theorem Tracks.active (h : Tracks P q) {i : Datum L} (hi : i ∈ live L q.2) :
    label i = P.y ∧ P.δ < -P.y * q.1 := by
  have hp := lt_of_lt_of_le (mem_live.mp hi) (h.2 i)
  have hs := pos_of_mul_pos_right hp (P.nn i)
  exact ⟨P.pure i (pos_of_mul_pos_left hp hs.le), sub_pos.mp hs⟩

theorem off_fixed {j : Fin m} (h : off L (S j).2) : update L ε η S j = S j := by
  have he : live L (S j).2 = ∅ :=
    Finset.eq_empty_of_forall_notMem fun i hi => (h i).not_gt (mem_live.mp hi)
  simp [update, he]

end MAIS.CoinLine.Mixed
