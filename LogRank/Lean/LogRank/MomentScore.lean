module

public import LogRank.RectangleCost

/-! An aggregate moment inequality selects a large almost
monochromatic rectangle. No factorization of the weights as a
probability on the two inputs is required. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Positive

open Finset Matrix
variable {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool}
    {G : Bool → X → Y → ℝ} {t k r : ℕ}

def rowCost (G : Bool → X → Y → ℝ) (f : X → Y → Bool) (t : ℕ) (b : Bool) : ℝ :=
  ∑ x, ∑ y, G (if b then f x y else !(f x y)) x y ^ t

def Wins (f : X → Y → Bool) (G : Bool → X → Y → ℝ) (r t : ℕ) : Prop :=
  (Fintype.card X:ℝ)*Fintype.card Y ≤ rowCost G f t true ∧
    2*r*rowCost G f t false ≤ rowCost G f t true ∧ 0 ≤ rowCost G f t false

def score (f : X → Y → Bool) (r : ℕ) (b : Bool) (x : X) (y : Y) : ℝ :=
  1 - (r:ℝ)*(if f x y = b then 0 else 1)

theorem win_score (h : Wins f G r t) :
    ∃ b, (Fintype.card X:ℝ)*Fintype.card Y ≤
      4*box (G b ^ t * score f r b) univ univ := by
  let A := fun b => box (G b ^ t * score f r b) univ univ
  have he : A true + A false = rowCost G f t true + (1-(r:ℝ))*rowCost G f t false := by
    simp only [A,box,rowCost,Pi.mul_apply,Pi.pow_apply,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    cases hx : f x y <;> simp [score,hx] <;> ring
  obtain ⟨h₁,h₂,h₃⟩ := h
  rcases le_total (A true) (A false) with h|h
  · refine ⟨false,?_⟩
    change _ ≤ 4*A false
    linarith
  refine ⟨true,?_⟩
  change _ ≤ 4*A true
  linarith

def target (S : Finset X) (T : Finset Y) (b : Bool) : Matrix ↥S ↥T ℝ :=
  Matrix.of fun _ _ => if b then 1 else 0

def misses (f : X → Y → Bool) (S : Finset X) (T : Finset Y) (b : Bool) :=
  nnz (bitMatrix (block f S T) - target S T b)

omit [Fintype X] [Fintype Y] in
theorem rank_target (S : Finset X) (T : Finset Y) (b : Bool) :
    (target S T b).rank ≤ 1 := by
  rw [show target S T b = Matrix.vecMulVec (fun _ : ↥S => if b then (1:ℝ) else 0)
    (fun _ : ↥T => 1) by ext i j; simp [target,Matrix.vecMulVec]]
  exact rank_vecMulVec_le _ _

omit [Fintype X] [Fintype Y] in
theorem miss_total (f : X → Y → Bool) (S : Finset X) (T : Finset Y) (b : Bool) :
    (misses f S T b : ℝ) = ∑ x ∈ S, ∑ y ∈ T, if f x y = b then (0:ℝ) else 1 := by
  classical
  rw [misses,Sparse.nnz_rows]
  push_cast
  rw [← Finset.sum_attach S]
  apply sum_congr (by simp)
  intro x _
  rw [← Finset.sum_attach T]
  simp only [Sparse.rowSupport,card_filter,Nat.cast_sum]
  apply sum_congr (by simp)
  intro y _
  cases b <;> cases hx : f x.val y.val <;> simp [block,target,hx]

omit [Fintype X] [Fintype Y] in
theorem score_total (f : X → Y → Bool) (r : ℕ) (b : Bool) (S : Finset X) (T : Finset Y) :
    box (score f r b) S T = (S.card:ℝ)*T.card-r*(misses f S T b:ℝ) := by
  simp only [box,score,miss_total,mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]

theorem Wins.extract (h : Wins f G r t) (hc : ∀ b, Cost (G b) ((2:ℝ)^k)) :
    ∃ (S : Finset X) (T : Finset Y) (b : Bool),
      Fintype.card X * Fintype.card Y ≤ 2^(k*t+2)*(S.card*T.card) ∧
      r*misses f S T b ≤ S.card*T.card := by
  obtain ⟨b,hb⟩ := win_score h
  obtain ⟨S,T,hst⟩ := ((hc b).power (by positivity) t).extract (score f r b)
  have he := hb.trans (mul_le_mul_of_nonneg_left hst (by norm_num))
  rw [score_total,← pow_mul,← mul_assoc,
    show (4:ℝ)*2^(k*t) = 2^(k*t+2) by rw [pow_add]; ring] at he
  have hp : (0:ℝ) < 2^(k*t+2) := by positivity
  have hm : (r:ℝ)*(misses f S T b:ℝ) ≤ S.card*(T.card:ℝ) := by
    have hh := nonneg_of_mul_nonneg_right ((show (0:ℝ) ≤ _ by positivity).trans he) hp
    exact sub_nonneg.mp hh
  have hx := he.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) hp.le)
  exact ⟨S,T,b,by exact_mod_cast hx,by exact_mod_cast hm⟩

end LogRank.Positive
