import ConeActionEnds

namespace ConeAction

open MeasureTheory

variable {V X : Type*} [MeasurableSpace X]

structure Piece (H : V → ℝ) (X : Type*) [MeasurableSpace X] where
  side : List (V × V)
  f : Density X
  μ : Measure X
  area_ok : Integrable f.ω μ
  flux_ok : Integrable (flux f) μ
  stokes : ∫ x, flux f x ∂μ = current H side

variable {H : V → ℝ}

noncomputable def energy (u : Piece H X) := ∫ x, u.f.ω x ∂u.μ
def escapes (u : Piece H X) := 0 < u.μ {x | u.f.χ x < 1 ∧ 0 < u.f.ω x}

theorem piece_ge (u : Piece H X) : current H u.side ≤ energy u :=
  u.stokes ▸ integrated_ge u.f u.area_ok u.flux_ok

theorem piece_gt (u : Piece H X) (h : escapes u) : current H u.side < energy u :=
  u.stokes ▸ integrated_gt u.f u.area_ok u.flux_ok h

noncomputable def total (v : List (Piece H X)) := (v.map energy).sum
def visits (v : List (Piece H X)) := v.flatMap Piece.side

theorem more (u : Piece H X) (v : List (Piece H X)) :
    total (u :: v) = energy u + total v := by
  simp [total]

theorem route (H : V → ℝ) (u : Piece H X) (v : List (Piece H X)) :
    current H (visits (u :: v)) = current H u.side + current H (visits v) := by
  unfold visits
  rw [List.flatMap_cons, join]

theorem walk_ge (v : List (Piece H X)) :
    current H (visits v) ≤ total v := by
  induction v with
  | nil => simp [current, visits, total]
  | cons u v ih => rw [more, route]; exact add_le_add (piece_ge u) ih

theorem walk_gt (v : List (Piece H X)) (h : ∃ u ∈ v, escapes u) :
    current H (visits v) < total v := by
  induction v with
  | nil => simp at h
  | cons u v ih =>
    rw [more, route]
    obtain ⟨w, hw, he⟩ := h
    rcases List.mem_cons.mp hw with rfl | hm
    · exact add_lt_add_of_lt_of_le (piece_gt w he) (walk_ge v)
    · exact add_lt_add_of_le_of_lt (piece_ge u) (ih ⟨w, hm, he⟩)

end ConeAction
