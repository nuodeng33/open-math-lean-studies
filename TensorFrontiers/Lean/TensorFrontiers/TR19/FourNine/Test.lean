module

public import TensorFrontiers.TR19.FourNine.Rules

/-! Encode four simultaneous singular slices with orthogonal middle
directions. The second arguments range over nested coordinate subspaces
of dimensions two, three, four and five. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Matrix

namespace TensorFrontiers.TR19.FourNine

open Hopf

abbrev Data := Many.Inputs sizes
abbrev Family := Point 5 → Point 5 → Point 6 → Point 7

def readAxis (n : ℕ) (j : Fin 9) (w : Data) : Point n :=
  fun i => if h : i.val < sizes j then w j ⟨i.val,h⟩ else 0

theorem axis_ne {n : ℕ} {j : Fin 9} {w : Data}
    (hs : sizes j ≤ n) (hw : w j ≠ 0) : readAxis n j w ≠ 0 := by
  intro h
  apply hw
  funext i
  have he := congrFun h (Fin.castLE hs i)
  simpa [readAxis,i.isLt] using he

theorem axis_cont (n : ℕ) (j : Fin 9) : Continuous (readAxis n j) := by
  apply continuous_pi
  intro i
  unfold readAxis
  split
  · exact (continuous_apply _).comp (continuous_apply _)
  exact continuous_const

theorem axis_flip (n : ℕ) (i j : Fin 9) (w : Data) :
    readAxis n j (Many.flip i w) =
      if i = j then -readAxis n j w else readAxis n j w := by
  funext t
  by_cases ht : t.val < sizes j
  · by_cases h : i = j
    · subst j
      simp [readAxis,ht,Many.flip]
    simp [readAxis,ht,Many.flip,h,Ne.symm h]
  by_cases h : i = j <;> simp [readAxis,ht,h]

def block (f : Family) (w : Data) (i : Fin 4) : Point 7 :=
  f (readAxis 5 0 w) (readAxis 5 (yi i) w) (readAxis 6 (zi i) w)

def orth (w : Data) (k : Fin 6) : ℝ :=
  readAxis 5 (yi (left k)) w ⬝ᵥ readAxis 5 (yi (right k)) w

def system (f : Family) (w : Data) (t : Fin 34) : ℝ :=
  if h : t.val < 28 then block f w ⟨t.val / 7,by omega⟩ ⟨t.val % 7,by omega⟩
  else orth w ⟨t.val-28,by omega⟩

variable (f : Family)
    (hf : Continuous (fun w : Point 5 × Point 5 × Point 6 => f w.1 w.2.1 w.2.2))
    (hx : ∀ x y z, f (-x) y z = -f x y z)
    (hy : ∀ x y z, f x (-y) z = -f x y z)
    (hz : ∀ x y z, f x y (-z) = -f x y z)

include hf in
theorem system_cont : Continuous (system f) := by
  apply continuous_pi
  intro t
  by_cases h : t.val < 28
  · simp only [system,h,dite_true]
    let i : Fin 4 := ⟨t.val / 7,by omega⟩
    have hb : Continuous (fun w => block f w i) :=
      hf.comp ((axis_cont 5 0).prodMk
        ((axis_cont 5 (yi i)).prodMk (axis_cont 6 (zi i))))
    exact (continuous_apply (⟨t.val % 7,by omega⟩ : Fin 7)).comp hb
  simp only [system,h,dite_false,orth,dotProduct]
  apply continuous_finsetSum
  intro j _
  exact ((continuous_apply j).comp (axis_cont 5 _)).mul
    ((continuous_apply j).comp (axis_cont 5 _))

include hx hy hz in
theorem block_sign (i : Fin 9) (w : Data) (t : Fin 4) (k : Fin 7) :
    block f (Many.flip i w) t k =
      if outputRule t i then -block f w t k else block f w t k := by
  have hy₀ : yi t ≠ 0 := (by decide +kernel : ∀ i, yi i ≠ 0) t
  have hz₀ : zi t ≠ 0 := (by decide +kernel : ∀ i, zi i ≠ 0) t
  have hne : yi t ≠ zi t := (by decide +kernel : ∀ i, yi i ≠ zi i) t
  by_cases h₀ : i = 0
  · subst i
    simp [block,axis_flip,outputRule,hx,hy₀.symm,hz₀.symm]
  by_cases h₁ : i = yi t
  · subst i
    simp [block,axis_flip,outputRule,hy,hy₀,hne]
  by_cases h₂ : i = zi t
  · subst i
    simp [block,axis_flip,outputRule,hz,hz₀,hne.symm]
  simp [block,axis_flip,outputRule,h₀,h₁,h₂]

theorem orth_sign (i : Fin 9) (w : Data) (t : Fin 6) :
    orth (Many.flip i w) t = if dotRule t i then -orth w t else orth w t := by
  have hne : ∀ j, yi (left j) ≠ yi (right j) := by decide +kernel
  by_cases h₁ : i = yi (left t)
  · subst i
    simp [orth,axis_flip,dotRule,hne t]
  by_cases h₂ : i = yi (right t)
  · subst i
    simp [orth,axis_flip,dotRule,(hne t).symm]
  simp [orth,axis_flip,dotRule,h₁,h₂]

include hx hy hz in
theorem system_sign (i : Fin 9) (w : Data) (t : Fin 34) :
    system f (Many.flip i w) t = if rule t i then -system f w t else system f w t := by
  by_cases h : t.val < 28
  · simp only [system,rule,h,dite_true]
    exact block_sign f hx hy hz i w _ _
  simp only [system,rule,h,dite_false]
  exact orth_sign i w _

theorem blocks_zero {w : Data} (h : system f w = 0) (i : Fin 4) : block f w i = 0 := by
  funext j
  let t : Fin 34 := ⟨i.val * 7 + j.val,by omega⟩
  have ht : t.val < 28 := by dsimp [t]; omega
  have hi : (⟨t.val / 7,by omega⟩ : Fin 4) = i := by apply Fin.ext; simp only [t]; omega
  have hj : (⟨t.val % 7,by omega⟩ : Fin 7) = j := by apply Fin.ext; simp only [t]; omega
  have he := congrFun h t
  simpa only [system,ht,dite_true,hi,hj,Pi.zero_apply] using he

theorem orth_zero {w : Data} (h : system f w = 0) (i j : Fin 4) (hne : i ≠ j) :
    readAxis 5 (yi i) w ⬝ᵥ readAxis 5 (yi j) w = 0 := by
  have ho (k : Fin 6) : orth w k = 0 := by
    let t : Fin 34 := ⟨k.val + 28,by omega⟩
    have ht : ¬ t.val < 28 := by dsimp [t]; omega
    have hk : (⟨t.val - 28,by omega⟩ : Fin 6) = k := by apply Fin.ext; simp [t]
    simpa only [system,ht,dite_false,hk,Pi.zero_apply] using congrFun h t
  have cover : ∀ a b : Fin 4, a ≠ b → ∃ k : Fin 6,
      (a = left k ∧ b = right k) ∨ (b = left k ∧ a = right k) := by decide +kernel
  obtain ⟨k,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := cover i j hne
  · exact ho k
  rw [dotProduct_comm]
  exact ho k

include hf hx hy hz in
theorem test (hs : Many.ZeroProperty 9)
    (hc : Many.coeff (List.ofFn rule) (fun i => sizes i - 1) = 1) :
    ∃ (x : Point 5) (y : Fin 4 → Point 5) (z : Fin 4 → Point 6),
      x ≠ 0 ∧ (∀ i, y i ≠ 0) ∧ (∀ i, z i ≠ 0) ∧
      (∀ i j, i ≠ j → y i ⬝ᵥ y j = 0) ∧ (∀ i, f x (y i) (z i) = 0) := by
  obtain ⟨w,hw,he⟩ := hs (n := sizes) (by decide +kernel) rule (by decide +kernel) hc
    (system f) (system_cont f hf) (system_sign f hx hy hz)
  have h₁ : ∀ i, sizes (yi i) ≤ 5 := by decide +kernel
  have h₂ : ∀ i, sizes (zi i) ≤ 6 := by decide +kernel
  exact ⟨readAxis 5 0 w,fun i => readAxis 5 (yi i) w,fun i => readAxis 6 (zi i) w,
    axis_ne (by decide) (hw 0),fun i => axis_ne (h₁ i) (hw _),
    fun i => axis_ne (h₂ i) (hw _),orth_zero f he,blocks_zero f he⟩

end TensorFrontiers.TR19.FourNine
