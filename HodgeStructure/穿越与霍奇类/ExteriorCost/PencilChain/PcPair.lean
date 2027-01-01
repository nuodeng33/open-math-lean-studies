import PcFill

namespace PencilChain
variable {V H J : Type} {K : Type} [Field K] [AddCommGroup V] [Module K V]
variable [AddCommGroup H] [Module K H]
variable {P : ℕ → Module.End K V} {U : ℕ → V →ₗ[K] H}
variable {T : ℕ → H →ₗ[K] V} {R : ℕ → Module.End K V}

variable {n : ℕ} {A : Fin (n+2) → Type} {e : V}
variable {F : V →ₗ[K] (∀ i, A i) → K} {j : ∀ i, A i}

structure BasisInputs (P : ℕ → Module.End K V) (F : V →ₗ[K] (∀ i, A i) → K)
    (j : ∀ i, A i) (e : V) : Prop where
  inj : Function.Injective F
  select : ∀ k ≤ n, ∀ v t, PairKeeps j k t → F (P k v) t = F v t
  reject : ∀ k ≤ n, ∀ v t, ¬ PairKeeps j k t → F (P k v) t = 0
  unit : F e j = 1
  rest : ∀ t, t ≠ j → F e t = 0
  pad : ∀ i, n < i → P i = 0

theorem actual (h : BasisInputs P F j e) :
    Tests P n F (PairKeeps j) j e :=
  ⟨h.inj,h.select,h.reject,fun k _ => pairSelf j k,pairLose j,h.unit,h.rest⟩

theorem rank_one [CharZero K] (h : Chart P U T R)
    (t : BasisInputs P F j e)
    (L : Submodule K (Module.End K H)) (a : Closed L)
    (b : ∀ k ≤ n, prod U (diff P T) k ∈ L) :
    ∃ Z ∈ L, One Z (U 0 e) :=
  aperture h (actual t) t.pad L a b

end PencilChain
