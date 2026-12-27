module

public import LogRank.MenuEdge
public import LogRank.GeneratorCriterion

/-!
For one prescribed exponent of suppression it suffices to detect
a weak edge under a bounded-density joint weighting. The matrix
is symmetric and needs only the common-list hypothesis.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Positive

open ProductGrowth Paired

def quota (A p r : ℕ) := (A+1)*height r^(p+1)

def Special {I : Type} [Fintype I] (g : I → I → Bool) (t : ℕ) : Prop :=
  let s := (bitMatrix g).rank
  let V := columns g
  3 ≤ s ∧ Function.swap g = g ∧
    ∃ k : ℕ, height s ^ t ≤ k ^ (t+1) ∧ ∃ C ≤ V, C*V = V*V ∧
      2*dim (C*C) = dim C * dim C + dim C ∧ 2^k * dim C ≤ 4*height s*s

def Test (t : ℕ) : Prop :=
  ∃ A p : ℕ, ∀ (I : Type) [Fintype I] [Nonempty I] (g : I → I → Bool),
    Special g t →
    let s := (bitMatrix g).rank
    let H := quota A p s
    Edge g H H (cap H H (max 4 s))

theorem quota_size (A p r : ℕ) :
    height r ≤ quota A p r ∧ A*height r^p+1 ≤ quota A p r := by
  have hh := height_pos r
  have he : 0 < height r^p := pow_pos hh p
  unfold quota
  rw [pow_succ,← mul_assoc]
  exact ⟨Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.succ_pos _) he),
    le_trans (show A*height r^p+1 ≤ (A+1)*height r^p by rw [Nat.succ_mul]; omega)
      (Nat.le_mul_of_pos_right _ hh)⟩

theorem double_height {r : ℕ} (hr : 3 ≤ r) :
    height (2 * max 4 r) + 1 ≤ 4*height r := by
  have hu : max 4 r ≤ r+1 := by omega
  have hh := height_pos r
  have he : 2*max 4 r < 2^(height (r+1)+1) := by
    rw [pow_succ']
    exact Nat.mul_lt_mul_of_pos_left (hu.trans_lt (lt_two_height _)) (by decide)
  have hx : height (2*max 4 r) ≤ height (r+1)+1 :=
    Nat.succ_le_of_lt (Nat.log_lt_of_lt_pow (by omega) he)
  have hs := height_succ r
  omega

theorem test_cost {A p r : ℕ} (hr : 3 ≤ r) :
    let H := quota A p r
    (H+3+H)*degree H (max 4 r)+6 ≤
      26*(A+1)^3*height r^((p+1)*3) := by
  let H := quota A p r
  have hh := (quota_size A p r).1
  have hp : 1 ≤ H := (height_pos _).trans_le hh
  have h₁ : H+3+H ≤ 5*H := by omega
  have h₂ : degree H (max 4 r) ≤ H*(4*H) :=
    Nat.mul_le_mul_left _ ((double_height hr).trans (Nat.mul_le_mul_left _ hh))
  apply (Nat.add_le_add_right (Nat.mul_le_mul h₁ h₂) 6).trans
  rw [pow_mul,Nat.mul_assoc 26,← mul_pow]
  change _ ≤ 26*H^3
  nlinarith only [show 1 ≤ H^3 from one_le_pow₀ hp]

theorem claim_iff_edge (t : ℕ) : Claim ↔ Test t := by
  constructor
  · intro hc
    obtain ⟨A,p,h⟩ := claim_iff_menus.mp hc
    refine ⟨A,p,fun I _ _ g _ => ?_⟩
    have hh := quota_size A p (bitMatrix g).rank
    exact edge_of_menus (h I I g) ((height_pos _).trans_le hh.1) hh.2 _
  rintro ⟨A,p,h⟩
  apply (claim_iff_list t).mpr
  refine ⟨26*(A+1)^3,(p+1)*3,fun I _ _ g hr hs hg => ?_⟩
  let s := (bitMatrix g).rank
  let H := quota A p s
  have hx := h I g ⟨hr,hs,hg⟩
  have hp : 0 < H := (height_pos _).trans_le (quota_size _ _ _).1
  have ht := hx.drop hp (le_max_left 4 s) (le_max_right 4 s)
  rw [hs,or_self] at ht
  obtain ⟨U,hU,hu⟩ := ht
  have hm : 3 ≤ s := hr
  have he : (max 4 s + 1)/2 = (s+1)/2 := by omega
  rw [he] at hu
  exact ⟨U,hU.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
    (test_cost hm))),hu⟩

end LogRank.Positive
