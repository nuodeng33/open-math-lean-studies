module

public import LogRank.GridMoment

/-! Restricting independent uniform lists along a fixed injection
gives independent uniform lists. The selected entries need not be
consecutive. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grid

open Finset LogRank.Positive Correlation
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {f : X → Y → Bool} {b : Bool} {n m k D R : ℕ}

open Signal

theorem avg_reindex {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (a : I ↪ J) (g : (I → X) → ℝ) :
    avg (fun z : J → X => g (z ∘ a)) = avg g := by
  classical
  let T := Set.range a
  let E := Equiv.ofInjective a a.injective
  let F : (J → X) ≃ (↥T → X) × (↥(Tᶜ) → X) :=
    Equiv.piEquivPiSubtypeProd (fun i => i ∈ T) (fun _ => X)
  let B : (↥T → X) ≃ (I → X) := E.symm.arrowCongr (Equiv.refl X)
  let U := fun z : (↥T → X) × (↥(Tᶜ) → X) => g (B z.1)
  have hh : avg (fun z : J → X => g (z ∘ a)) = avg U :=
    avg_equiv F _ _ (fun z => rfl)
  rw [hh,avg_prod]
  change avg (fun z : ↥T → X => avg (fun _ : ↥(Tᶜ) → X => g (B z))) = avg g
  simp only [avg_const]
  exact avg_equiv B _ _ (fun _ => rfl)

theorem expected {N : ℕ} (f : X → Y → Bool) (b : Bool)
    (a c : Fin m ↪ Fin N) :
    avg (fun u : Fin N → X => avg fun v : Fin N → Y =>
      allColor f b (u ∘ a) (v ∘ c)) = moment f b m m := by
  have he (u : Fin m → X) :
      avg (fun v : Fin N → Y => allColor f b u (v ∘ c)) =
      avg (fun v : Fin m → Y => allColor f b u v) :=
    avg_reindex c (allColor f b u)
  simp only [he]
  rw [← moment_eq]
  exact avg_reindex a (fun u : Fin m → X => avg (allColor (m := m) f b u))

end LogRank.Grid
