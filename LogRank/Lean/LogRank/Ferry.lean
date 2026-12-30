module

public import LogRank.CoupledEvent

/-! A trace estimate for every prior yields a large branch inside
each surviving set of rows. The prior is supported on that set. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Ferry

open Finset Matrix
variable {I X Z : Type} [Fintype I] [Fintype X] [Fintype Z]
  {a t : ℝ} {d : ℕ} {z : X → Z → ℝ}
  {G₀ Q : X → Matrix I I ℝ} {G₁ : X → X → Matrix I I ℝ}
  {p : X → ℝ} {L : Matrix X X ℝ} {T : Finset X}

private theorem trace_average
    (he : ∀ x i, (G₁ x i).trace = (Q x * G₀ i).trace)
    (hx : ∀ x, (G₁ x x).trace ≤ a / 32)
    (hp : Paths.Mass p) (h₀ : Angle.price p G₀ ≤ a)
    (hpay : 32 * |Angle.tiltBill p L Q G₀| ≤ Angle.price p G₀ + a) :
    (∑ x, ∑ i, (L x i)^2 * (G₁ x i).trace) ≤ 3 * a / 32 := by
  have hh : (∑ x, p x * (G₁ x x).trace) ≤ a / 32 := by
    calc
      _ ≤ ∑ x, p x * (a / 32) :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hx x) (hp.1 x)
      _ = _ := by rw [← Finset.sum_mul,hp.2,one_mul]
  have hu : Angle.tiltBill p L Q G₀ =
      (∑ x, p x * (G₁ x x).trace) - ∑ x, ∑ i, (L x i)^2 * (G₁ x i).trace := by
    simp only [Angle.tiltBill,Angle.transfer,Matrix.mul_sub,Matrix.mul_sum,Matrix.mul_smul,
      trace_sub,trace_sum,trace_smul,smul_eq_mul,sum_sub_distrib,he]
  linarith only [hu,hh,h₀,hpay,neg_le_abs (Angle.tiltBill p L Q G₀)]

private theorem entry_support
    (h : Angle.Bridge p t z L) (hp : Paths.Mass p)
    (hs : ∀ x ∉ T, p x = 0) (x i : X) (hpos : 0 < (L x i)^2) :
    x ∈ T ∧ i ∈ T := by
  constructor
  · by_contra hx
    have hle := single_le_sum (f := fun j => (L x j)^2)
      (fun j _ => sq_nonneg _) (mem_univ i)
    rw [h.rows hp.1,hs x hx] at hle
    exact hpos.not_ge hle
  · by_contra hi
    have hle := single_le_sum (f := fun j => (L j i)^2)
      (fun j _ => sq_nonneg _) (mem_univ x)
    rw [h.cols hp.1,hs i hi] at hle
    exact hpos.not_ge hle

private theorem trace_event [DecidableEq X]
    (h : Angle.Bridge p t z L) (hp : Paths.Mass p)
    (hs : ∀ x ∉ T, p x = 0) (ha : 0 < a)
    (hn : ∀ x i, 0 ≤ (G₁ x i).trace)
    (hc : (∑ x, ∑ i, (L x i)^2 * (G₁ x i).trace) ≤ 3 * a / 32) :
    13 / 16 ≤ Angle.event L
      (fun x => univ.filter fun i => x ∈ T ∧ i ∈ T ∧ (G₁ x i).trace ≤ a / 2) := by
  let S x := univ.filter fun i => x ∈ T ∧ i ∈ T ∧ (G₁ x i).trace ≤ a / 2
  have hb : Angle.mass L * (a / 2) ≤ Angle.event L S * (a / 2) +
      ∑ x, ∑ i, (L x i)^2 * (G₁ x i).trace := by
    rw [Angle.mass_sum,Angle.event,Finset.sum_mul,Finset.sum_mul,← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    unfold S
    rw [sum_filter,Finset.sum_mul,Finset.sum_mul,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    split
    · exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (hn x i))
    · rename_i hbad
      rw [zero_mul,zero_add]
      rcases (sq_nonneg (L x i)).eq_or_lt with hzero | hpos
      · rw [← hzero,zero_mul,zero_mul]
      have hm := entry_support h hp hs x i hpos
      exact mul_le_mul_of_nonneg_left (le_of_not_ge
        (fun hle => hbad ⟨hm.1,hm.2,hle⟩)) hpos.le
  rw [h.mass hp,one_mul] at hb
  change 13 / 16 ≤ Angle.event L S
  apply le_of_mul_le_mul_right _ ha
  linarith only [hb,hc]

theorem large_branch_four
    (he : ∀ x i, (G₁ x i).trace = (Q x * G₀ i).trace)
    (hx : ∀ x, (G₁ x x).trace ≤ a / 32)
    (hn : ∀ x i, 0 ≤ (G₁ x i).trace)
    (ha : 0 < a)
    (hpay : ∀ p, Paths.Mass p → ∀ L, Angle.Bridge p t z L →
      32 * |Angle.tiltBill p L Q G₀| ≤ Angle.price p G₀ + a)
    (hT : T.Nonempty) (hT₀ : ∀ i ∈ T, (G₀ i).trace ≤ a)
    (ht : 0 ≤ t) (hd : 0 < d) (hz : ∀ i, 8*t*(z i ⬝ᵥ z i) ≤ d) :
    ∃ x ∈ T, T.card ≤ 4 * (Fintype.card Z + 1)^d *
      (T.filter fun i => (G₁ x i).trace ≤ a / 2).card := by
  classical
  have hcard : 0 < (T.card : ℝ) := by exact_mod_cast card_pos.mpr hT
  let p x : ℝ := if x ∈ T then (T.card : ℝ)⁻¹ else 0
  have hp : Paths.Mass p := by
    refine ⟨fun x => by unfold p; split <;> positivity,?_⟩
    simp only [p,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,
      mul_inv_cancel₀ hcard.ne']
  have hs : ∀ x ∉ T, p x = 0 := fun x hx => ite_eq_right hx
  have h₀ : Angle.price p G₀ ≤ a := by
    calc
      _ ≤ ∑ i, p i * a := by
        refine sum_le_sum fun i _ => ?_
        by_cases hi : i ∈ T
        · exact mul_le_mul_of_nonneg_left (hT₀ i hi) (hp.1 i)
        rw [hs i hi,zero_mul,zero_mul]
      _ = _ := by rw [← Finset.sum_mul,hp.2,one_mul]
  obtain ⟨L,hL⟩ := Angle.bridge ht z p
  have hh := trace_event hL hp hs ha hn (trace_average he hx hp h₀ (hpay p hp L hL))
  let S x := univ.filter fun i => x ∈ T ∧ i ∈ T ∧ (G₁ x i).trace ≤ a / 2
  change 13 / 16 ≤ Angle.event L S at hh
  obtain ⟨x,hxT,hmax⟩ := exists_max_image T (fun x => (S x).card) hT
  let b := ((S x).card : ℝ) * (T.card : ℝ)⁻¹
  have hb : ∀ j, ∑ i ∈ S j, p i ≤ b := by
    intro j
    by_cases hj : j ∈ T
    · calc
        _ ≤ ∑ _i ∈ S j, (T.card : ℝ)⁻¹ := by
          refine sum_le_sum fun i _ => ?_
          unfold p
          split <;> simp [hcard.le]
        _ ≤ b := by
          rw [sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hmax j hj) (by positivity)
    · simp only [S,hj,false_and,filter_false,sum_empty]
      unfold b
      positivity
  have hy : 8*t * (∑ i, p i * (z i ⬝ᵥ z i)) ≤ d := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ i, p i * d := by
        refine sum_le_sum fun i _ => ?_
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (hz i) (hp.1 i)
      _ = _ := by rw [← Finset.sum_mul,hp.2,one_mul]
  have hu := hL.event_bound hp ht (by unfold b; positivity) hb d hd hy
  have hbranch : 1 ≤ (T.card : ℝ)⁻¹ *
      (4 * (Fintype.card Z + 1 : ℝ)^d * (S x).card) := by
    unfold b at hu
    linarith only [hh,hu]
  rw [le_inv_mul_iff₀ hcard,mul_one] at hbranch
  have heq : S x = T.filter fun i => (G₁ x i).trace ≤ a / 2 := by
    ext i
    simp [S,hxT]
  rw [heq] at hbranch
  exact ⟨x,hxT,by exact_mod_cast hbranch⟩

theorem large_branch
    (he : ∀ x i, (G₁ x i).trace = (Q x * G₀ i).trace)
    (hx : ∀ x, (G₁ x x).trace ≤ a / 32)
    (hn : ∀ x i, 0 ≤ (G₁ x i).trace)
    (ha : 0 < a)
    (hpay : ∀ p, Paths.Mass p → ∀ L, Angle.Bridge p t z L →
      32 * |Angle.tiltBill p L Q G₀| ≤ Angle.price p G₀ + a)
    (hT : T.Nonempty) (hT₀ : ∀ i ∈ T, (G₀ i).trace ≤ a)
    (ht : 0 ≤ t) (hd : 0 < d) (hz : ∀ i, 8*t*(z i ⬝ᵥ z i) ≤ d) :
    ∃ x ∈ T, T.card ≤ 8 * (Fintype.card Z + 1)^d *
      (T.filter fun i => (G₁ x i).trace ≤ a / 2).card := by
  obtain ⟨x,hxT,hle⟩ := large_branch_four he hx hn ha hpay hT hT₀ ht hd hz
  exact ⟨x,hxT,hle.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))⟩

end LogRank.Ferry
