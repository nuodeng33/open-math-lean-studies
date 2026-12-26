module

public import TensorFrontiers.TR10.Cubic.Upper.Cochain

/-! The determinant sum only involves the ordinary tetrahedra, and there
it is the alternating product of three primary edge cochains. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace TensorFrontiers.TR10.Cubic.Upper

variable {α κ γ : Type}

def ordinary (tag : α → Option γ) (F : Fin 4 → α) : Prop :=
  ∀ i, tag (F i) = none

def chain (q : α → α → ℂ) (F : Fin 4 → α) : Vec :=
  ![q (F 0) (F 1), q (F 1) (F 2), q (F 2) (F 3)]

def differences (x : Vec) : Vec := ![x 0, x 0 + x 1, x 0 + x 1 + x 2]

def edgeCup [Fintype κ] (tag : α → Option γ) (F : κ → Fin 4 → α)
    (x y z : α → α → ℂ) : ℂ :=
  ∑ u, if ordinary tag (F u) then vol (chain x (F u)) (chain y (F u)) (chain z (F u))
    else 0

theorem vol_differences (x y z : Vec) :
    vol (differences x) (differences y) (differences z) = vol x y z := by
  simp [vol,differences]
  ring

variable [Fintype γ] {p : κ → α → ℂ} {tag : α → Option γ} {f b : γ → α → α → ℂ}
    {base : κ → α} {F : κ → Fin 4 → α}

theorem Cochains.diff_eq (H : Cochains p tag base f b)
    (hv : ∀ u i, p u (F u i) ≠ 0)
    (a : γ) {u : κ} (ho : ordinary tag (F u)) :
    diff F (primary base f a) u = differences (chain (f a) (F u)) := by
  have he (i j : Fin 4) := H.closed a u (base u) (F u i) (F u j)
    (H.center u).1 (hv u i) (hv u j) (H.center u).2 (by simp [ho i]) (by simp [ho j])
  funext i
  fin_cases i <;> simp [diff,primary,differences,chain,← he]

theorem Cochains.collar_zero (H : Cochains p tag base f b)
    (hv : ∀ u i, p u (F u i) ≠ 0)
    {a d : γ} (had : a ≠ d) {u : κ} {i : Fin 4} (hi : tag (F u i) = some a) :
    diff F (primary base f d) u = 0 := by
  have hf (j : Fin 4) : f d (base u) (F u j) = 0 :=
    (H.collar (F u i) a ⟨u,F u i,hv u i,hv u i,hi⟩ u (hv u i) _ (hv u j)).2 d (Ne.symm had)
  funext j
  simp [diff, primary, hf]

theorem Cochains.cup [Fintype κ] (H : Cochains p tag base f b)
    (hv : ∀ u i, p u (F u i) ≠ 0)
    {a e : γ} (hae : a ≠ e) (d : γ) :
    cupSum F (primary base f a) (primary base f e) (primary base f d) =
      edgeCup tag F (f a) (f e) (f d) := by
  apply Finset.sum_congr rfl
  intro u _
  by_cases ho : ordinary tag (F u)
  · rw [ite_eq_left ho, H.diff_eq hv a ho, H.diff_eq hv e ho, H.diff_eq hv d ho,
      vol_differences]
  rw [ite_eq_right ho]
  obtain ⟨i,hi⟩ := not_forall.mp ho
  cases he : tag (F u i) with
  | none => exact False.elim (hi he)
  | some r =>
    by_cases hr : r = a
    · subst r
      rw [H.collar_zero hv hae he]
      simp [vol]
    rw [H.collar_zero hv hr he]
    simp [vol]

theorem Tables.seam_eq {h w : γ → κ → α → ℂ}
    {c : κ → ℂ} {P : γ → α → α → ℂ} {a : γ} {i j k : α} {E : Finset κ}
    {left right : κ → α} {D : ℂ} (H : Tables p tag h w f b)
    (s : Seam p c tag P a i j k E left right D)
    (hl : ∀ u ∈ E, tag (left u) = none)
    (hr : ∀ u ∈ E, tag (right u) = none) :
    (∑ u ∈ E, (h a u (left u) - h a u (right u))) = ∑ u ∈ E, f a (right u) (left u) := by
  apply Finset.sum_congr rfl
  intro u hu
  have hv := s.weight u hu
  have hx : p u (left u) ≠ 0 := by intro hz; simp [hz] at hv
  have hy : p u (right u) ≠ 0 := by intro hz; simp [hz] at hv
  exact H.diff a u _ _ hy hx (by simp [hr u hu]) (by simp [hl u hu])

end TensorFrontiers.TR10.Cubic.Upper
