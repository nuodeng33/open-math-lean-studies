module

public import LogRank.CapStep
public import LogRank.BasisApprox
public import LogRank.StableSelection
public import LogRank.SparseDirection

/-! Iterate a rank bound on translated moment matrices without
growing the set of original coordinates. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Caps
open Finset

variable {X I : Type} [Fintype X] [Fintype I] {v : X → I → ℝ} {K d : ℕ}

def Control (v : X → I → ℝ) (d K : ℕ) : Prop :=
  ∀ z : I → ℝ, (moment (fun x => v x-z) d).rank ≤ K^d

theorem Control.within (h : Control v d K) (S : Finset X) (z : I → ℝ) :
    (moment (fun i : ↥S => v i.val-z) d).rank ≤ K^d :=
  ((moment (fun x => v x-z) d).rank_submatrix_le (Subtype.val : ↥S → X)
    (Subtype.val : ↥S → X)).trans (h z)

theorem Control.reduce (h : Control v d K) (hK : 0 < K) (hd : 0 < d)
    (S : Finset X) (z : I → ℝ) {R : ℝ} (hR : 0 ≤ R) (hs : ∀ x ∈ S, normSq (v x-z) ≤ R) :
    ∃ U ⊆ S, S.card ≤ (2*K^d+1)*U.card ∧ ∃ u : I → ℝ,
      ∀ x ∈ U, normSq (v x-u) ≤ ratio K*R := by
  classical
  let w (i : ↥S) := v i.val-z
  let A := moment w d
  have hm : A.rank ≤ K^d := h.within S z
  obtain ⟨c,hc⟩ := cover_step w hR hK hd hm (fun i => hs _ i.property)
  choose a ha using hc
  obtain ⟨i,hi⟩ := Sparse.large_class univ a
  let U := univ.filter (fun y => a y = i)
  refine ⟨ambient U,Sparse.ambient_subset U,?_,z+c i,?_⟩
  · rw [stable_ambient_card]
    rw [card_univ,Fintype.card_coe,Fintype.card_option,Fintype.card_prod,Fintype.card_fin,
      Fintype.card_bool] at hi
    unfold A at hm
    exact hi.trans (Nat.mul_le_mul_right _ (by omega))
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_ambient.mp hx
  rw [← sub_sub,← (mem_filter.mp hy).2]
  exact ha y

theorem Control.refine_many (h : Control v d K) (hK : 0 < K) (hd : 0 < d)
    (S : Finset X) (z : I → ℝ) {R : ℝ} (hR : 0 ≤ R) (hs : ∀ x ∈ S, normSq (v x-z) ≤ R)
    (t : ℕ) :
    ∃ U ⊆ S, S.card ≤ (2*K^d+1)^t*U.card ∧ ∃ u : I → ℝ,
      ∀ x ∈ U, normSq (v x-u) ≤ ratio K^t*R := by
  induction t with
  | zero => exact ⟨S,le_rfl,by simp,z,by simpa using hs⟩
  | succ t ih =>
    obtain ⟨A,ha,hc,w,hw⟩ := ih
    obtain ⟨U,hu,hm,u,hh⟩ :=
      h.reduce hK hd A w (mul_nonneg (pow_nonneg (ratio_nonneg hK) _) hR) hw
    refine ⟨U,hu.trans ha,?_,u,?_⟩
    · rw [pow_succ,Nat.mul_assoc]
      exact hc.trans (Nat.mul_le_mul_left _ hm)
    rw [pow_succ',mul_assoc]
    exact hh

theorem ratio_block (hK : 0 < K) :
    ratio K^(4*K^2) ≤ 1/2 := by
  have hp : 0 < (K:ℝ) := by exact_mod_cast hK
  calc
    _ ≤ Real.exp (-(step K)^2)^(4*K^2) := by
      apply pow_le_pow_left₀ (ratio_nonneg hK)
      unfold ratio
      linarith [Real.add_one_le_exp (-(step K)^2)]
    _ = Real.exp (-1) := by
      rw [← Real.exp_natCast_mul]
      congr 1
      unfold step
      push_cast
      field_simp
      ring
    _ ≤ _ := by
      rw [Real.exp_neg,← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 1])

theorem ratio_iter (hK : 0 < K) (m : ℕ) :
    ratio K ^ (4*K^2*m) ≤ (1/2:ℝ)^m := by
  rw [pow_mul]
  exact pow_le_pow_left₀ (pow_nonneg (ratio_nonneg hK) _) (ratio_block hK) _

def depth (K r : ℕ) := 4*K^2*(7*(height r+3))

def size (K d r : ℕ) := (2*K^d+1)^depth K r

theorem accuracy {r : ℕ} (hK : 0 < K) :
    ratio K ^ depth K r * (r+1:ℝ) < cubicRadius r ^ 2 := by
  have hh : (r+1:ℝ) ≤ 2 ^ height r := by exact_mod_cast (lt_two_height r)
  have hu : 4*((r:ℝ)+1)+1 < 2^(height r+3) := by
    rw [pow_add]
    linarith
  have hx : (r+1:ℝ) < 2^(height r+3) := by linarith
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (ratio_iter hK (7*(height r+3))) (by positivity)) ?_
  unfold cubicRadius
  rw [one_div,one_div,inv_pow,inv_pow,← div_eq_inv_mul,← one_div,← pow_mul,
    div_lt_div_iff₀ (by positivity) (by positivity),one_mul]
  have hf := mul_lt_mul_of_pos_right hx (by positivity :
    0 < (4*((r:ℝ)+1)+1)^(3*2))
  apply hf.trans_le
  apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (by positivity) hu.le (3*2)) (by positivity))
  rw [← pow_mul,← pow_add]
  exact le_of_eq (by congr 1; omega)

end LogRank.Caps
