module

public import TensorFrontiers.TR10.Cubic.Local.Active

/-! Separated stars force all three leading coefficients to be active. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Filter Topology Matrix
open scoped Classical

namespace TensorFrontiers.TR10.Cubic.Local

variable {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [Fintype κ]
  {σ : Place R} {T : Cube ι} {p : κ → ι → ℂ} {c : κ → ℂ}

open scoped Matrix
variable [DecidableEq ι] [DecidableEq κ]
  {i : ι} {A : κ → ℂ} {s : Run σ T p c} {C : Chart p c i A}
variable {j k : ι} {B D : κ → ℂ} {J : Chart p c j B} {K' : Chart p c k D}
  {X : Center s C} {Y : Center s J} {Z : Center s K'}

theorem disjoint_at {t : κ} {x : κ → R} (hx : At s i x) (ht : t ∉ C.S) :
    σ.res (x t) = 0 := (at_red hx t).trans (not_ne_iff.mp (mt (C.support t).mpr ht))

theorem disjoint_zero {t : κ} (h : Disjoint C.S J.S) (ht : t ∈ C.S) (Y : Center s J) :
    σ.res (Y.f t) = 0 := disjoint_at Y.row (Finset.disjoint_left.mp h ht)

theorem mixed_forces [IsDomain R] (hij : Disjoint C.S J.S) (hik : Disjoint C.S K'.S)
    (hjk : Disjoint J.S K'.S) (ht : T i j k ≠ 0)
    (X : Center s C) (Y : Center s J) (Z : Center s K') :
    Nonempty (Active X) := by
  rcases X.dichotomy with h|h
  · exfalso
    have hm := X.saturates s.P (fun a _ => raw_at s a)
    have hs : Tiny σ s.ε (1 * starForm C.S (s.w * X.f) Y.f Z.f) :=
      star_tiny hm Y.f Z.f (fun _ ha => disjoint_zero hij ha Y)
        (fun _ ha => disjoint_zero hik ha Z) _ _
        (fun a _ b _ => by rw [one_mul];exact X.divide dvd_rfl h (raw_at _ _) (raw_at _ _))
        (fun a _ => by rw [one_mul];exact X.divide dvd_rfl h (raw_at _ _) Y.row)
        (fun a _ => by rw [one_mul];exact X.divide dvd_rfl h (raw_at _ _) Z.row)
    rw [one_mul] at hs

    have hf : Tiny σ s.ε (form s.w X.f Y.f Z.f) := by
      rw [form,← Finset.sum_add_sum_compl C.S]
      refine hs.add (Tiny.sum ?_)
      intro t htc
      have hx := dvd_mul_of_dvd_right (h t (Finset.mem_compl.mp htc)) (s.w t)
      by_cases hty : t ∈ J.S
      · exact Tiny.of_mem (dvd_mul_of_dvd_left hx _) (disjoint_zero hjk hty Z)
      exact (Tiny.of_mem hx (disjoint_at Y.row hty)).mul _
    obtain ⟨a,ha,hh⟩ := at_eval X.row Y.row Z.row
    rw [ha] at hf
    exact ht (hh.symm.trans (hf.cancel s.nz))
  exact h

/-- Neighboring coordinates to use as a basis on one star. Only the
columns indexed by C.B need to be normalized ordinary rows. -/
structure Neighbors (s : Run σ T p c) (C : Chart p c i A) where
  P : Matrix κ ι R
  row : ∀ l ∈ C.B, At s l (fun t => P t l)
  bound : ∀ l ∈ C.B, ∀ t, p t l = 0 → s.ε ∣ P t l

theorem neighbors [IsDomain R] (s : Run σ T p c) (C : Chart p c i A)
    (h : ∀ l ∈ C.B, Nonempty (Chart p c l 0)) : Nonempty (Neighbors s C) := by
  have aux (l : ι) : ∃ x, At s l x ∧ (l ∈ C.B → ∀ t, p t l = 0 → s.ε ∣ x t) := by
    by_cases hl : l ∈ C.B
    · let W := Classical.choice (h l hl)
      let U := Classical.choice (center_exists s W)
      exact ⟨U.f,U.row,fun _ t ht => U.quiet_of_zero t (fun hu => (W.support t).mp hu ht)⟩
    exact ⟨_,raw_at _ _,fun h' => (hl h').elim⟩
  choose f hf hg using aux
  exact ⟨Matrix.of fun t l => f l t,fun l _ => hf l,hg⟩

end TensorFrontiers.TR10.Cubic.Local
