import PcMeet

namespace PencilChain

variable {K H V : Type} [Field K]
variable [AddCommGroup H] [Module K H] [AddCommGroup V] [Module K V]
variable {P : ℕ → Module.End K V} {U : ℕ → V →ₗ[K] H} {D : ℕ → H →ₗ[K] V}

theorem image (h : Tubes P U D) (a : Exact P U D) (i n : ℕ) (y : H) :
    (∃ x, depth P U D i n x = y) ↔
    ∃ v, Here P i n v ∧ U i v = y := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,every h i n (D i x),rfl⟩
  · rintro ⟨v,z,rfl⟩
    obtain ⟨x,hx⟩ := (a i v (z i le_rfl (by omega))).2
    exact ⟨x,by rw [eval,hx,fix _ _ _ z]⟩

def Closed (L : Submodule K (Module.End K H)) :=
  ∀ {A B : Module.End K H}, A ∈ L → B ∈ L → com A B ∈ L

theorem act [CharZero K] (h : Tubes P U D)
    (L : Submodule K (Module.End K H)) (a : Closed L) (i n : ℕ)
    (all : ∀ j, i ≤ j → j ≤ i+n → prod U D j ∈ L) : depth P U D i n ∈ L := by
  induction n generalizing i with
  | zero =>
    rw [start h]
    exact all i le_rfl le_rfl
  | succ n ih =>
    have e := all i le_rfl (by omega)
    have f := ih (i+1) (fun j p q => all j (by omega) (by omega))
    have v := a e (a e f)
    rw [twoSteps h] at v
    have t := L.smul_mem (2:K)⁻¹ v
    rwa [inv_smul_smul₀ (by exact two_ne_zero)] at t

end PencilChain
