import OrbitCoWeight
import OrbitCoSpecial

namespace OrbitCo

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
variable {L : Submodule K (Operators K V)} {e : V} {p : V →ₗ[K] K}

def RayStable (a : K) (L : Submodule K (Operators K V)) (U : Submodule K V) : Prop :=
  ∀ (q : V →ₗ[K] K) (v : V), q v = 1 → normalized a q v L →
    ∀ x ∈ U, ray q v a x ∈ U

def Generated (a : K) (L : Submodule K (Operators K V)) : Prop :=
  ∀ U : Submodule K V, RayStable a L U → U = ⊥ ∨ U = ⊤

def Scalars (L : Submodule K (Operators K V)) : Prop :=
  ∀ f ∈ L, ∃ c : K, ∀ x, f x = c • x

variable {a : K} [CharZero K]

theorem noWeight (neq : a ≠ a⁻¹) (gen : Generated a L) (ns : ¬ Scalars L)
    (w : Operators K V → K) : weight L w = ⊥ := by
  rcases gen (weight L w) (fun _ _ hp hn _ hx => weightStable hp neq hn w hx) with h | h
  · exact h
  exfalso
  apply ns
  intro f hf
  refine ⟨w f, ?_⟩
  intro x
  have he : x ∈ weight L w := by rw [h]; exact Submodule.mem_top
  exact he f hf

variable [FiniteDimensional K V]

theorem raysAct (neq : a ≠ a⁻¹) (gen : Generated a L)
    (ns : ¬ Scalars L) : acts L := by
  classical
  intro U st
  by_cases ne : U = ⊥
  · exact Or.inl ne
  obtain ⟨P, sub, hp, nz, mn⟩ := minimal st ne
  have rs : RayStable a L P := by
    intro q v _ hn x hx
    change x + (a - 1) • (q x • v) ∈ P
    apply P.add_mem hx
    apply P.smul_mem
    by_cases hv : v ∈ P
    · exact P.smul_mem _ hv
    by_cases hq : q x = 0
    · rw [hq,zero_smul]; exact P.zero_mem
    have lt : P ⊓ LinearMap.ker q < P := by
      refine lt_of_le_not_ge inf_le_left ?_
      intro h
      exact hq (h hx).2
    have h0 := mn _ lt (cutStable hp hv neq hn)
    have ww := cutWeight hp h0 hx hq
    rw [noWeight neq gen ns] at ww
    have xx : x = 0 := ww
    exact False.elim (hq (by rw [xx, map_zero]))
  have pp := (gen P rs).resolve_left nz
  rw [pp] at sub
  exact Or.inr (top_unique sub)

theorem raySpecial (neq : a ≠ a⁻¹) (gen : Generated a L) (ns : ¬ Scalars L)
    (br : brackets L) (hp : p e = 1) (norm : normalized a p e L) :
    LinearMap.ker (LinearMap.trace K V) ≤ L :=
  special hp neq norm br (raysAct neq gen ns)

end OrbitCo