module

public import LogRank.CellTests

/-! Paired binary tests. A coordinate specifies a bit only when
both parties agree. A failure of a crossed entry forces opposite
specified bits, by taking a mixed difference of the score. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Literals

open Finset Profile
variable {X Y : Type} {f : X → Y → Bool} {b : Bool}
  {m n d k r h : ℕ}

variable {U : X → Fin m → Bool} {V : Y → Fin m → Bool}

def together (f : X → Y → Bool) (b : Bool) (U : X → Fin m → Bool)
    (V : Y → Fin m → Bool) (z : Cell f b) (i : Fin m) (t : Bool) :=
  U z.val.1 i = t ∧ V z.val.2 i = t

theorem consistent (f : X → Y → Bool) (b : Bool) (U : X → Fin m → Bool)
    (V : Y → Fin m → Bool) : Consistent (together f b U V) :=
  fun _ _ _ _ h₁ h₂ => h₁.1.symm.trans h₂.1

def bit (t : Bool) : ℝ := if t then 1 else 0

def aligned (u v u' v' : Bool) := (u = v → u' = v' → u = u')

theorem opposite {u v u' v' : Bool} (h : aligned u v u' v') :
    (bit u - bit u')*(bit v - bit v') ≤ 0 := by
  cases u <;> cases v <;> cases u' <;> cases v' <;> simp [aligned,bit] at h ⊢

def score (U : X → Fin m → Bool) (V : Y → Fin m → Bool)
    (a : X → ℝ) (c : Y → ℝ) (w : Fin m → ℝ) (x : X) (y : Y) :=
  a x + c y + ∑ i, w i * bit (U x i) * bit (V y i)

def Fit (f : X → Y → Bool) (b : Bool) (U : X → Fin m → Bool) (V : Y → Fin m → Bool) :=
  ∃ (a : X → ℝ) (c : Y → ℝ) (w : Fin m → ℝ), (∀ i, 0 ≤ w i) ∧
    ∀ x y, |score U V a c w x y - colorMatrix f b x y| < 1/4

theorem increase {z z' : Cell f b} (h : Compatible (together f b U V) z z')
    (a : X → ℝ) (c : Y → ℝ) {w : Fin m → ℝ} (hw : ∀ i, 0 ≤ w i) :
    score U V a c w z.val.1 z.val.2 + score U V a c w z'.val.1 z'.val.2 ≤
      score U V a c w z.val.1 z'.val.2 + score U V a c w z'.val.1 z.val.2 := by
  have hh (i : Fin m) : aligned (U z.val.1 i) (V z.val.2 i) (U z'.val.1 i) (V z'.val.2 i) :=
    fun h₁ h₂ => h i _ _ ⟨rfl,h₁.symm⟩ ⟨rfl,h₂.symm⟩
  have he := sum_nonpos (s := univ) fun i _ => mul_nonpos_of_nonneg_of_nonpos
    (hw i) (opposite (hh i))
  simp only [mul_sub,sub_mul,sum_sub_distrib,← mul_assoc] at he
  unfold score
  linarith only [he]

theorem Fit.guards (e : Fit f b U V) : Guards f b (together f b U V) := by
  obtain ⟨a,c,w,hw,he⟩ := e
  intro z z' h
  by_contra hn
  have h₁ := (abs_lt.mp (he z.val.1 z.val.2)).1
  have h₂ := (abs_lt.mp (he z'.val.1 z'.val.2)).1
  have h₃ := (abs_lt.mp (he z.val.1 z'.val.2)).2
  have h₄ := (abs_lt.mp (he z'.val.1 z.val.2)).2
  simp only [colorMatrix_apply,z.property,z'.property,hn,↓reduceIte] at h₁ h₂ h₃ h₄
  have hu := increase h a c hw
  split at h₄ <;> linarith

end LogRank.Literals
