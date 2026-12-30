import OutletPairing

namespace RulingTrace
open Finset Equiv
noncomputable section

variable {a b : ℕ} {I G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
  [Fintype I] [DecidableEq I]

theorem canonical_value {X Y : Type*} [Fintype X] [DecidableEq X] (e : X ≃ Y) :
    delta e e = 1 := by
  simpa using delta_basis e 1

theorem cycle_to_layer (c : DoubleCover G) {D : Layers a b} (hr : respects D)
    (s l : ℚ) (hs : s ≠ 0) (hl : l ≠ 0) (x y : Wds I c → ℚ)
    (hx : ∀ w, x w - y w = l * (alternate (traceTable I c) w : ℚ))
    (hdec : (∀ m r, m+2*r = a+2*b → D m r = 0) →
       ∑ t, pairing s (x t) (y t) (x t) (y t) = 0) :
    D a b id id id ≠ 0 ∧ ∀ m r, m+2*r = a+2*b → r ≠ b → D m r = 0 := by
  have hv : x (origin I c) ≠ y (origin I c) := by
    apply sub_ne_zero.mp
    rw [hx,alternate_dot (origin I c)]
    exact mul_ne_zero hl (by exact_mod_cast (peak (I := I) c).ne')
  exact retrieve hr s hs x y hv hdec

theorem sextic {D : Layers 22 4} (hr : respects D)
    (x y : Wds (Fin 5) (cyclic 3) → ℚ)
    (hx : ∀ w, x w - y w =
      (alternate (traceTable (Fin 5) (cyclic 3)) w : ℚ))
    (hdec : (∀ m r, m+2*r = 30 → D m r = 0) →
       ∑ t, pairing 1 (x t) (y t) (x t) (y t) = 0) :
    (∃ z : ℚ, z ≠ 0 ∧ ∀ w : Fin 21 → Fin 21, reduce (D 22 4) w =
        (delta (Equiv.refl _) w : ℚ) * z) ∧
    ∀ m r, m+2*r = 30 → r ≠ 4 → D m r = 0 := by
  have h := cycle_to_layer (cyclic 3) hr 1 1 one_ne_zero one_ne_zero
    x y (by simpa using hx) hdec
  exact ⟨⟨_,h.1,remaining_volume (a := 21) (hr 22 4 rfl)⟩,h.2⟩

theorem bidegree {D : Layers 20 2} (hr : respects D)
    (x y : Wds (Fin 6) (cyclic 2) → ℚ)
    (hx : ∀ w, x w - y w =
      2^24 * (alternate (traceTable (Fin 6) (cyclic 2)) w : ℚ))
    (hdec : (∀ m r, m+2*r = 24 → D m r = 0) →
       ∑ t, pairing 1 (x t) (y t) (x t) (y t) = 0) :
    D 20 2 id id id ≠ 0 ∧ ∀ m r, m+2*r = 24 → r ≠ 2 → D m r = 0 :=
  cycle_to_layer (cyclic 2) hr 1 (2^24) one_ne_zero (by positivity) x y hx hdec

end
end RulingTrace
