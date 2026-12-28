module

public import LogRank.BlockWindow
public import LogRank.Width

/-! An unambiguous system of short local messages gives a nonnegative factorization. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BlockLift

open Finset
variable {n m : ℕ}


open scoped Classical
open PolygonXC

variable {X Y U : Type} [Fintype U]

theorem message_width (f : X → Y → Bool) (P : U → X → Y → Prop) (r : U → X → Fin m)
    (hf : ∀ x y, f x y = true ↔ ∃ u, P u x y)
    (hu : ∀ {u v x y}, P u x y → P v x y → u = v)
    (he : ∀ {u x x' y}, r u x = r u x' → P u x y → P u x' y) :
    Width (bitMatrix f) (Fintype.card (U × Fin m)) := by
  let V (y : Y) (z : U × Fin m) : ℝ :=
    if ∃ x, r z.1 x = z.2 ∧ P z.1 x y then 1 else 0
  let A (x : X) (z : U × Fin m) : ℝ := if r z.1 x = z.2 then 1 else 0
  let e := (Fintype.equivFin (U × Fin m)).symm
  refine ⟨fun x i => A x (e i),fun _ _ => by dsimp only [A]; split <;> simp,
    fun y => ⟨fun i => V y (e i),fun _ => by dsimp only [V]; split <;> simp,fun x => ?_⟩⟩
  have hev (z : U × Fin m) : A x z * V y z ≠ 0 → r z.1 x = z.2 ∧ P z.1 x y := by
    intro h
    have hs : r z.1 x = z.2 := by
      by_contra hh
      simp [A,hh] at h
    refine ⟨hs,?_⟩
    unfold V at h
    split at h
    next hk =>
      obtain ⟨x',hx,hp⟩ := hk
      exact he (hx.trans hs.symm) hp
    simp at h
  symm
  refine (Fintype.sum_equiv e _ (fun z => A x z * V y z) (fun _ => rfl)).trans ?_
  rw [bitMatrix_apply]
  by_cases hb : f x y = true
  · obtain ⟨u,hp⟩ := (hf x y).mp hb
    rw [ite_eq_left hb,sum_eq_single (u,r u x)]
    · have hy : ∃ z, r u z = r u x ∧ P u z y := ⟨x,rfl,hp⟩
      simp [A,V,hy]
    · intro v _ hne
      by_contra hd
      obtain ⟨hh,hv⟩ := hev v hd
      have hj := hu hv hp
      exact hne (Prod.ext hj (hh.symm.trans (congrArg (fun z => r z x) hj)))
    · simp
  rw [ite_eq_right hb]
  apply sum_eq_zero
  intro z _
  by_contra hd
  exact hb ((hf x y).mpr ⟨z.1,(hev z hd).2⟩)

abbrev capacity (n : ℕ) := Fintype.card (Key n × Fin (2^(2050*n)))

theorem width_upper (B : Board n) : Width (bitMatrix (relation B)) (capacity n) := by
  have he (u : Key n) :
      Nonempty ((↥(window B u) → Letter) ↪ Fin (2^(2050*n))) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; exact alphabet_size B u)
  let e (u : Key n) := Classical.choice (he u)
  exact message_width _ (accepts B) (fun u x => e u (readBits B u x)) (relation_iff B)
    accepts_unique (fun {u _ _ _} h => same_read ((e u).injective h))

end LogRank.BlockLift
