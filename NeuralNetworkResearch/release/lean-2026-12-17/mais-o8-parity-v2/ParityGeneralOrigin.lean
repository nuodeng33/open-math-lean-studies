import ParityGeneralFinite
/-! # Injective shifted mirrors settle a nonpositive probe at the origin -/
noncomputable section
namespace MAIS.CoinLine.ParityGeneral
open Mixed Finset Filter Real Set
open scoped Topology
open Parity (State a u sep dominated_increment convergence_of_increment sign_persistence)

variable {L : ℕ} {ε : ℝ}


theorem half_bounds (L : ℕ) : ceiling L ≤ L ∧ L ≤ 2*ceiling L ∧ L/2 ≤ ceiling L := by
  unfold ceiling
  omega

theorem half_width (hL : 8 ≤ L) : 4 ≤ ceiling L := by unfold ceiling; omega

theorem plain_weight {i : Datum L} (h : c i ≠ L) :
    weight ε i = minWeight L ε := by
  unfold weight minWeight
  rw [if_neg (fun h' => h ((encoded i).2.2.2.2.mp h')),zero_add]

theorem negative_plain {i : Datum L} (hi : c i < p i) : weight ε i = minWeight L ε :=
  plain_weight (Nat.ne_of_lt (hi.trans_le (encoded i).1))

def swapped (d : ℕ) (i j : Datum L) := p j = c i+d ∧ c j = p i+d

theorem swap_exists (i : Datum L) {d : ℕ}
    (hc : c i + d ≤ L) (hp : 1 ≤ p i + d) (hp' : p i + d ≤ L) :
    ∃ j : Datum L, swapped d i j := by
  exact (encoding_bijective _ _ hc hp hp'
    (fun h => (encoded i).2.2.2.1 (Nat.add_right_cancel h).symm)).exists

theorem swap_inj {d : ℕ} {i j k : Datum L} (hi : swapped d i j) (hk : swapped d k j) :
    i = k := by
  have en := encoded i
  exact (encoding_bijective _ _ en.1 en.2.1 en.2.2.1 en.2.2.2.1).unique
    (show p i = p i ∧ c i = c i from ⟨rfl,rfl⟩)
    ⟨Nat.add_right_cancel (hk.2.symm.trans hi.2), Nat.add_right_cancel (hk.1.symm.trans hi.1)⟩


def posMask (L : ℕ) (U : Hidden) := (live L U).filter (fun i => p i < c i)
def negMask (L : ℕ) (U : Hidden) := (live L U).filter (fun i => c i < p i)
def charge (L : ℕ) (ε : ℝ) (S : State) (i : Datum L) :=
  Mixed.residual ε S i * ip (x i) (probe L)

theorem charge_pos (hp : Epsilon ε) (S : State) (i : Datum L) : 0 < charge L ε S i := by
  unfold charge
  apply mul_pos (res_pos hp.1 hp.2 S i)
  rw [probe_pair]
  simp [ip,x]
  positivity

theorem vectorField_diff (S : State) :
    vectorField L ε S (probe L) =
      ∑ i ∈ posMask L (u S), charge L ε S i - ∑ i ∈ negMask L (u S), charge L ε S i := by
  unfold vectorField posMask negMask
  rw [sum_filter,sum_filter,←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rcases lt_or_gt_of_ne (encoded i).2.2.2.1 with h|h
  · simp only [flow,charge,label,if_pos h,if_neg h.not_gt,mul_one,sub_zero]
  · simp only [flow,charge,label,if_pos h,if_neg h.not_gt,mul_neg_one,zero_sub,neg_mul]

theorem shift_charge (hp : Epsilon ε) {S : State} (ha : 0 < a S) {i j : Datum L}
    (hi : p i < c i) (ht : c i < L) (hs : swapped 1 i j) :
    charge L ε S i < charge L ε S j := by
  have hj : c j < p j := by rw [hs.1,hs.2]; omega
  have hf (k : Datum L) : 0 ≤ f S (x k) := by
    rw [f,Fin.sum_univ_one]
    exact mul_nonneg ha.le (le_max_right _ _)
  have he := weight_pos hp.1 hp.2 i
  rw [plain_weight (Nat.ne_of_lt ht)] at he
  have hx : Mixed.residual ε S i ≤ minWeight L ε / 2 := by
    unfold Mixed.residual
    rw [plain_weight (Nat.ne_of_lt ht),label,if_pos hi,one_mul]
    exact div_le_div_of_nonneg_left he.le (by norm_num) (by linarith [Real.one_le_exp (hf i)])
  have hy : minWeight L ε/2 ≤ Mixed.residual ε S j := by
    unfold Mixed.residual
    rw [negative_plain hj,label,if_neg hj.not_gt,neg_one_mul]
    exact div_le_div_of_nonneg_left he.le (by positivity)
      (by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf j))])
  have hb : 0 < (ceiling L : ℝ) := by
    exact_mod_cast (show 0 < ceiling L by have := (encoded i).2.2.1; unfold ceiling; omega)
  have hpp : (p i : ℝ) < p j := by exact_mod_cast (show p i < p j by rw [hs.1];omega)
  have hz : ip (x i) (probe L) < ip (x j) (probe L) := by
    simp only [ip,x,probe_pair,mul_zero,add_zero]
    exact add_lt_add_left (mul_lt_mul_of_pos_right hpp hb) _
  unfold charge
  exact (mul_le_mul_of_nonneg_right hx (by rw [probe_pair]; unfold ip x; positivity)).trans_lt
    ((mul_lt_mul_of_pos_left hz (by positivity)).trans_le
    (mul_le_mul_of_nonneg_right hy (by rw [probe_pair]; unfold ip x; positivity)))

theorem mirror_decrease (hp : Epsilon ε) {S : State} (ha : 0 < a S)
    (hl : (live L (u S)).Nonempty)
    (hs : ∀ i ∈ posMask L (u S), ∃ j ∈ negMask L (u S), c i < L ∧ swapped 1 i j) :
    vectorField L ε S (probe L) < 0 := by
  classical
  rw [vectorField_diff,sub_neg]
  by_cases h : (posMask L (u S)).Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp h,sum_empty]
    obtain ⟨i,hi⟩ := hl
    refine sum_pos (fun i _ => charge_pos hp S i) ⟨i,mem_filter.mpr ⟨hi,?_⟩⟩
    exact lt_of_le_of_ne (not_lt.mp (fun hh => h ⟨i,mem_filter.mpr ⟨hi,hh⟩⟩))
      (encoded i).2.2.2.1.symm
  choose! fn hf htop hswap using hs
  have him : Set.InjOn fn (↑(posMask L (u S)) : Set (Datum L)) := by
    intro i hi j hj eq
    apply swap_inj (hswap i hi)
    rw [eq]
    exact hswap j hj
  calc
    _ < ∑ i ∈ posMask L (u S), charge L ε S (fn i) :=
       sum_lt_sum_of_nonempty h (fun i hi => shift_charge hp ha (mem_filter.mp hi).2
         (htop i hi) (hswap i hi))
    _ = ∑ j ∈ (posMask L (u S)).image fn, charge L ε S j := (sum_image him).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg
      (by rintro j hj; obtain ⟨i,hi,rfl⟩ := mem_image.mp hj; exact hf i hi)
      (fun i _ _ => (charge_pos hp S i).le)

set_option maxHeartbeats 500000 in
theorem origin_slope (hL : 8 ≤ L) (hp : Epsilon ε) {S : State} (ha : 0 < a S)
    (hl : (live L (u S)).Nonempty) (hd : 0 < -sep (u S)) (hu : |(u S).1| ≤ -sep (u S))
    (hw : w L S ≤ 0) : vectorField L ε S (probe L) < 0 := by
  let r := (u S).2.1
  let D := -sep (u S)
  let h := (ceiling L : ℝ)
  have he : (u S).2.2 = r-D := by unfold r D sep; ring
  have hf : (u S).1+r*h ≤ 0 := by simpa only [w,probe_pair,gate,mul_zero,add_zero] using hw
  have hhw : 0 < h := by unfold h; exact_mod_cast (show 0 < ceiling L from by have := half_width hL;omega)
  have eh : (L:ℝ) ≤ 2*h := by unfold h; exact_mod_cast (half_bounds L).2.1
  have gr (i : Datum L) : g (u S) i = (u S).1 + r*(p i+c i)-D*(c i) := by
    simp only [g,gate,x,he,r]
    ring
  have hr : 0 < r := by
    obtain ⟨i,hi⟩ := hl
    have hi := mem_live.mp hi
    rw [gr] at hi
    by_contra! hr
    have hc : 1 ≤ (c i : ℝ) := by exact_mod_cast (encoded i).2.1
    linarith only [hi,(abs_le.mp hu).2,mul_nonpos_of_nonpos_of_nonneg hr
      (show 0 ≤ (p i : ℝ)+ c i by positivity),mul_le_mul_of_nonneg_left hc hd.le]
  apply mirror_decrease hp ha hl
  intro i hi
  obtain ⟨hgi,hpi⟩ := mem_filter.mp hi
  have hgi := mem_live.mp hgi
  have ht : c i < L := by
    by_contra! hc
    have hc := (encoded i).2.2.1.antisymm hc
    have hp' : (p i:ℝ) + 1 ≤ L := by exact_mod_cast (hc ▸ hpi)
    rw [gr,hc] at hgi
    have hh : r*h ≤ D := by linarith only [hf,(abs_le.mp hu).1]
    have hLL : 0 < (L:ℝ) := by exact_mod_cast (show 0 < L by omega)
    have h1 := mul_le_mul_of_nonneg_left hp' hr.le
    have h2 := mul_le_mul_of_nonneg_right hh hLL.le
    have h3 : (L:ℝ)*h ≥ 2*L-h := by
      have hk : (4:ℝ) ≤ h := by unfold h; exact_mod_cast half_width hL
      nlinarith only [mul_le_mul_of_nonneg_left hk hLL.le,hhw]
    nlinarith only [hgi,hf,h1,h2,mul_le_mul_of_nonneg_left h3 hr.le,hr]
  obtain ⟨j,hj⟩ := swap_exists i (d:=1) (by omega) (by omega) (by omega)
  refine ⟨j,mem_filter.mpr ⟨mem_live.mpr ?_,by rw [hj.1,hj.2]; omega⟩,ht,hj⟩
  rw [gr] at hgi ⊢
  rw [hj.1,hj.2]
  have hxc : (p i:ℝ)+1 ≤ c i := by exact_mod_cast hpi
  push_cast
  nlinarith only [hgi,hr,mul_le_mul_of_nonneg_left hxc hd.le]

#print axioms origin_slope


end MAIS.CoinLine.ParityGeneral
