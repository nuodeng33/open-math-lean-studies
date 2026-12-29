module

public import LogRank.WeavePattern
public import LogRank.WeaveNorm

/-! An explicit factorization before removal of terms with extra crossings. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Weave

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Real BlockTilt
variable {s t c₀ d₀ ρ : ℝ}

variable [Fintype I] {a : X → I → ℝ} {b₀ : Y → I → ℝ}

def first (a : X → I → ℝ) (b₀ : Y → I → ℝ) (m n : ℕ) (p : X × Y) :=
  (√(count m n))⁻¹ • packet (Fin (m+1+n)) (a p.1) (b₀ p.2) (m+1)

def last (a : X → I → ℝ) (b₀ : Y → I → ℝ) (m n : ℕ) (p : X × Y) :=
  (√(count m n))⁻¹ • packet (Fin (m+1+n)) (a p.1) (b₀ p.2) m

def joined (a : X → I → ℝ) (b₀ : Y → I → ℝ) (t : ℝ) (m n : ℕ) (p q : X × Y) :=
  ∑ j ∈ range (min m n + 1), weight m n t j *
       turn j (layer a b₀ (m-j) (n-j)) p q

theorem UnitPair.crossed (hc : UnitPair a b₀ t) (p q : X × Y) (m n : ℕ) :
    first a b₀ m n p ⬝ᵥ last a b₀ m n q = joined a b₀ t m n p q := by
  have hv := count_pos m n
  rw [first,last,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    ← mul_assoc,← sq,inv_pow,sq_sqrt hv.le,packet_dot _ _ _ _ (Fintype.card_fin (m+1+n)),
    pairing,joined,mul_sum,mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [hc.term p q (Nat.le_of_lt_succ (mem_range.mp hj)),weight]
  have hh := Nat.choose_pos (Nat.le_add_right (m+1) n)
  unfold count
  field_simp

omit [Fintype I] in
theorem normalized {D : Type} [Fintype D] (v : D → ℝ)
    (hc : 0 < s) (he : s = t*((m:ℝ)+1)) (h : v ⬝ᵥ v ≤ t*ρ) :
    (m+1:ℝ)*(((√s)⁻¹ • v) ⬝ᵥ ((√s)⁻¹ • v)) ≤ ρ := by
  rw [sq_smul,inv_pow,sq_sqrt hc.le,mul_left_comm,inv_mul_le_iff₀ hc,he]
  exact (mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ m+1)).trans_eq (by ring)

theorem UnitPair.first_sq (hc : UnitPair a b₀ t) (p : X × Y)
    (h : size m n t ≤ ρ) (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1/4) :
    (m+1:ℝ)*(first a b₀ m n p ⬝ᵥ first a b₀ m n p) ≤ 1+4*ρ/3 := by
  unfold first
  apply normalized _ (count_pos m n) (show count m n =
     ((m+1+n).choose (m+1):ℝ)*(m+1:ℝ) from rfl)
  apply packet_bound (Fintype.card_fin _) (hc.left _) (hc.right _) (hc.cross _ _) _ h₀ h₁
  apply le_trans _ h
  unfold size
  push_cast
  gcongr
  linarith

theorem UnitPair.last_sq (hc : UnitPair a b₀ t) (p : X × Y)
    (h : size m n t ≤ ρ) (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1/4) :
    (n+1:ℝ)*(last a b₀ m n p ⬝ᵥ last a b₀ m n p) ≤ 1+4*ρ/3 := by
  unfold last
  apply normalized _ (count_pos m n) (other_count m n)
  apply packet_bound (by rw [Fintype.card_fin]; omega) (hc.left _) (hc.right _) (hc.cross _ _) _ h₀ h₁
  apply le_trans _ h
  unfold size
  push_cast
  gcongr
  linarith

end LogRank.Weave
