module

public import TensorFrontiers.TR19.FourPfaffian.Select
public import TensorFrontiers.TR19.Xor.Witness

/-! In a 3 × 3 array of 6 × p contractions, four singular pencils can be
chosen simultaneously on disjoint pairs. For p = 6 and p = 7 the resulting
bound is sharp. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Matrix

namespace TensorFrontiers.TR19.FourPfaffian

open Pencil Reduction TensorFrontiers.TR19.Small FourMixed

variable {p : ℕ}

/-- A vanishing Pfaffian saves two units for a square pair and one when
there is a single excess column. -/
theorem pair_loss {A B : Block p} (h : ∀ a b : ℝ, Bound (a • A + b • B) (a^2 + b^2))
    (hz : pf (A * Bᵀ) = 0) : matSq A + matSq B ≤ (p : ℝ) + 4 := by
  obtain ⟨v,hv,he⟩ := singular hz
  have hs : cross A B *ᵥ v = 0 := by simpa [cross] using he
  have hh : Five.PencilBound (lin A) (lin B) := by
    intro a b z
    have hb := h a b z.ofLp
    rw [Matrix.vecMul_add,Matrix.vecMul_smul,Matrix.vecMul_smul] at hb
    rw [← Rigidity.sq_vec, ← Rigidity.sq_vec]
    change vecSq (a • (lin A z).ofLp + b • (lin B z).ofLp) ≤ _
    rw [lin_apply,lin_apply]
    exact hb
  have h' := singular_pair (by decide) hh hv hs
  norm_num at h'
  linarith only [h']

variable {T : Tensor ![3,3,6,p]} {x u y v : Axis}

theorem row_loss (hp : 0 < p) (h : spectral ![3,3,6,p] T ≤ 1)
    (hx : vecSq x = 1) (hy : Axes y v)
    (hz : pf (block T x y * (block T x v)ᵀ) = 0) :
    matSq (block T x y) + matSq (block T x v) ≤ (p : ℝ) + 4 := by
  refine pair_loss (fun a b => ?_) hz
  have hb := product_bound hp h x (a • y + b • v)
  rwa [add_y,block_y,block_y,hx,one_mul,hy.combo] at hb

theorem column_loss (hp : 0 < p) (h : spectral ![3,3,6,p] T ≤ 1)
    (hy : vecSq y = 1) (hx : Axes x u)
    (hz : pf (block T x y * (block T u y)ᵀ) = 0) :
    matSq (block T x y) + matSq (block T u y) ≤ (p : ℝ) + 4 := by
  refine pair_loss (fun a b => ?_) hz
  have hb := product_bound hp h (a • x + b • u) y
  rwa [add_x,block_x,block_x,hy,mul_one,hx.combo] at hb

theorem upper (hz : Hopf.Many.ZeroProperty 4) (hp : 0 < p)
    (T : Tensor ![3,3,6,p]) (h : spectral ![3,3,6,p] T ≤ 1) :
    frobSq ![3,3,6,p] T ≤ 4 * ((p : ℝ) + 4) + 6 := by
  obtain ⟨x,u,y,v,hx,hy,hs⟩ := selection T hz
  have h₁ := row_loss hp h hx.first hy.left (congrFun hs 2)
  have h₂ := row_loss hp h hx.second hy.right (congrFun hs 3)
  have h₃ := column_loss hp h hy.first hx.right (congrFun hs 4)
  have h₄ := column_loss hp h hy.second hx.left (congrFun hs 5)
  have h₅ := matSq_le (unit_bound hp h hx.third hy.third)
  norm_num at h₅
  rw [hx.split ![3,6,p] T]
  simp only [hy.split ![6,p],pack_sq]
  unfold block at h₁ h₂ h₃ h₄ h₅
  linarith only [h₁,h₂,h₃,h₄,h₅]

theorem exact_value (hz : Hopf.Many.ZeroProperty 4) (hp : p = 6 ∨ p = 7) :
    tau ![3,3,6,p] = 1 / Real.sqrt (4 * ((p : ℝ) + 4) + 6) := by
  have hn : ∀ i, 0 < ![3,3,6,p] i := by rcases hp with rfl | rfl <;> decide
  have hu : ∀ i, ![3,3,6,p] i ≤ 8 := by rcases hp with rfl | rfl <;> decide
  have hc : 0 < 4 * ((p : ℝ) + 4) + 6 := by positivity
  apply (normalize_bound hn hc (upper hz (by omega))).2.mpr
  obtain ⟨S,hS,hT⟩ := Xor.available _ hn hu
  refine ⟨S,hT,hS.trans ?_⟩
  rcases hp with rfl | rfl
  · rw [show Xor.counts 4 ![3,3,6,6] 0 = 46 by decide +kernel]
    norm_num
  rw [show Xor.counts 4 ![3,3,6,7] 0 = 50 by decide +kernel]
  norm_num

theorem six (hz : Hopf.Many.ZeroProperty 4) :
    tau ![3,3,6,6] = 1 / Real.sqrt 46 := by
  rw [exact_value hz (Or.inl rfl)]
  norm_num

theorem seven (hz : Hopf.Many.ZeroProperty 4) :
    tau ![3,3,6,7] = 1 / Real.sqrt 50 := by
  rw [exact_value hz (Or.inr rfl)]
  norm_num

end TensorFrontiers.TR19.FourPfaffian
