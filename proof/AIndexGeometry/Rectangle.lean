module

public import AIndexGrid.Plane

@[expose] public section
namespace MultiplicationBudget.AIndexGeometry
open unitInterval Set
open MultiplicationBudget.AIndexGrid
noncomputable section

def seg (a b : ℝ) : Path a b where
  toFun := linear a b
  continuous_toFun := by unfold linear; fun_prop
  source' := linear_zero ..
  target' := linear_one ..

def line (a b : ℝ × ℝ) : Path a b where
  toFun t := (linear a.1 b.1 t,linear a.2 b.2 t)
  continuous_toFun := by unfold linear; fun_prop
  source' := by simp
  target' := by simp

def rect (l r b t : ℝ) : Path (l,b) (l,b) :=
  (((line (l,b) (r,b)).trans (line (r,b) (r,t))).trans
    (line (r,t) (l,t))).trans (line (l,t) (l,b))
def a0 : ℝ := -3*Real.pi/4
def a1 : ℝ := -Real.pi/4
def a2 : ℝ := Real.pi/4
def a3 : ℝ := 3*Real.pi/4
def a4 : ℝ := 5*Real.pi/4
def anglePath : Path a0 a4 := (((seg a0 a1).trans (seg a1 a2)).trans (seg a2 a3)).trans (seg a3 a4)
theorem angle_gap : a4 = a0+2*Real.pi := by unfold a4 a0; ring

def sameSide (q : ℝ × ℝ) (a : ℝ) : Prop :=
  (q.1<0 ∧ Real.cos a<0) ∨ (0<q.1 ∧ 0<Real.cos a) ∨
  (q.2<0 ∧ Real.sin a<0) ∨ (0<q.2 ∧ 0<Real.sin a)

theorem sync_trans {U V : Type*} [TopologicalSpace U] [TopologicalSpace V]
    {u₀ u₁ u₂ : U} {v₀ v₁ v₂ : V} (R : U → V → Prop)
    (γ : Path u₀ u₁) (δ : Path u₁ u₂) (α : Path v₀ v₁) (β : Path v₁ v₂)
    (hγ : ∀ t, R (γ t) (α t)) (hδ : ∀ t, R (δ t) (β t)) :
    ∀ t, R ((γ.trans δ) t) ((α.trans β) t) := by
  intro t
  rw [Path.trans_apply,Path.trans_apply]
  split_ifs
  · exact hγ _
  · exact hδ _

theorem bend_linear (a b : ℝ) (hab : a ≤ b) (u : I) : a ≤ linear a b u ∧ linear a b u ≤ b := by
  unfold linear
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hab) u.property.1]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr u.property.2)]

theorem rect_sameSide (l r b t : ℝ) (hl : l<0) (hr : 0<r) (hb : b<0) (ht : 0<t) :
    ∀ u : I, sameSide (rect l r b t u) (anglePath u) := by
  unfold rect anglePath
  apply sync_trans
  · apply sync_trans
    · apply sync_trans
      · intro u
        have ha := bend_linear a0 a1 (by unfold a0 a1; linarith [Real.pi_pos]) u
        change sameSide (linear l r u,linear b b u) (linear a0 a1 u)
        right; right; left
        constructor
        · simpa [linear] using hb
        · apply Real.sin_neg_of_neg_of_neg_pi_lt <;> unfold a0 a1 at ha ⊢ <;> linarith [Real.pi_pos]
      · intro u
        have ha := bend_linear a1 a2 (by unfold a1 a2; linarith [Real.pi_pos]) u
        change sameSide (linear r r u,linear b t u) (linear a1 a2 u)
        right; left
        constructor
        · simpa [linear] using hr
        · apply Real.cos_pos_of_mem_Ioo
          unfold a1 a2 at ha ⊢
          exact ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
    · intro u
      have ha := bend_linear a2 a3 (by unfold a2 a3; linarith [Real.pi_pos]) u
      change sameSide (linear r l u,linear t t u) (linear a2 a3 u)
      right; right; right
      constructor
      · simpa [linear] using ht
      · apply Real.sin_pos_of_pos_of_lt_pi <;> unfold a2 a3 at ha ⊢ <;> linarith [Real.pi_pos]
  · intro u
    have ha := bend_linear a3 a4 (by unfold a3 a4; linarith [Real.pi_pos]) u
    change sameSide (linear l l u,linear t b u) (linear a3 a4 u)
    left
    constructor
    · simpa [linear] using hl
    · apply Real.cos_neg_of_pi_div_two_lt_of_lt <;> unfold a3 a4 at ha ⊢ <;> linarith [Real.pi_pos]

def circlePoint (R a : ℝ) : ℝ × ℝ := (R*Real.cos a,R*Real.sin a)
def blend (s : I) (x y : ℝ × ℝ) : ℝ × ℝ :=
  ((1-(s:ℝ))*x.1+(s:ℝ)*y.1,(1-(s:ℝ))*x.2+(s:ℝ)*y.2)

theorem rect_blend_nonzero (l r b t R : ℝ) (hl : l<0) (hr : 0<r) (hb : b<0) (ht : 0<t)
    (hR : 0<R) (s u : I) : blend s (rect l r b t u) (circlePoint R (anglePath u)) ≠ (0,0) := by
  obtain h|h|h|h := rect_sameSide l r b t hl hr hb ht u <;> intro he
  · have hz := congrArg Prod.fst he
    change (1-(s:ℝ))*(rect l r b t u).1+(s:ℝ)*(R*Real.cos (anglePath u)) = 0 at hz
    have hy := mul_neg_of_pos_of_neg hR h.2
    by_cases hs : (s:ℝ)=0
    · simp [hs] at hz; linarith [h.1]
    · have hp : 0 < (s:ℝ) := lt_of_le_of_ne s.property.1 (Ne.symm hs)
      linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr s.property.2) h.1.le,mul_neg_of_pos_of_neg hp hy]
  · have hz := congrArg Prod.fst he
    change (1-(s:ℝ))*(rect l r b t u).1+(s:ℝ)*(R*Real.cos (anglePath u)) = 0 at hz
    have hy := mul_pos hR h.2
    by_cases hs : (s:ℝ)=0
    · simp [hs] at hz; linarith [h.1]
    · have hp : 0 < (s:ℝ) := lt_of_le_of_ne s.property.1 (Ne.symm hs)
      linarith [mul_nonneg (sub_nonneg.mpr s.property.2) h.1.le,mul_pos hp hy]
  · have hz := congrArg Prod.snd he
    change (1-(s:ℝ))*(rect l r b t u).2+(s:ℝ)*(R*Real.sin (anglePath u)) = 0 at hz
    have hy := mul_neg_of_pos_of_neg hR h.2
    by_cases hs : (s:ℝ)=0
    · simp [hs] at hz; linarith [h.1]
    · have hp : 0 < (s:ℝ) := lt_of_le_of_ne s.property.1 (Ne.symm hs)
      linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr s.property.2) h.1.le,mul_neg_of_pos_of_neg hp hy]
  · have hz := congrArg Prod.snd he
    change (1-(s:ℝ))*(rect l r b t u).2+(s:ℝ)*(R*Real.sin (anglePath u)) = 0 at hz
    have hy := mul_pos hR h.2
    by_cases hs : (s:ℝ)=0
    · simp [hs] at hz; linarith [h.1]
    · have hp : 0 < (s:ℝ) := lt_of_le_of_ne s.property.1 (Ne.symm hs)
      linarith [mul_nonneg (sub_nonneg.mpr s.property.2) h.1.le,mul_pos hp hy]
end
end MultiplicationBudget.AIndexGeometry
