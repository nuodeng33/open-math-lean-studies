import OrbitCoAd
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace OrbitCo

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
variable {L : Submodule K (Operators K V)} {e : V} {p : V →ₗ[K] K}

def weight (L : Submodule K (Operators K V)) (w : Operators K V → K) :
    Submodule K V where
  carrier := {x | ∀ f ∈ L, f x = w f • x}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy f hf
    rw [map_add, hx f hf, hy f hf, smul_add]
  smul_mem' := by
    intro c x hx f hf
    rw [map_smul, hx f hf, smul_comm]

theorem nilKills {x : V} {A : Operators K V} {b : K}
    (ev : A x = b • x) (hz : A (A x) = 0) : A x = 0 := by
  by_cases he : b = 0
  · rw [ev, he, zero_smul]
  have z : b • A x = 0 := by rw [← map_smul, ← ev, hz]
  exact (smul_eq_zero.mp z).resolve_left he

variable {a : K}

theorem weightStable [CharZero K] (hp : p e = 1) (neq : a ≠ a⁻¹) (norm : normalized a p e L)
    (w : Operators K V → K) {x : V} (hx : x ∈ weight L w) :
    ray p e a x ∈ weight L w := by
  have h : p x • e ∈ weight L w := by
    intro f hf
    obtain ⟨hl,hr⟩ := block hp neq norm f hf
    have lo := nilKills (hx _ hl) (by simp [lower, hp])
    have up := nilKills (hx _ hr) (by simp [upper, hp])
    have eq : f (p x • e) - w f • (p x • e) =
        lower p e (f e) x - upper p e (p.comp f) x := by
      simp [lower,upper,hx f hf]
      module
    rw [lo,up,sub_self] at eq
    exact sub_eq_zero.mp eq
  change x + (a-1) • (p x • e) ∈ weight L w
  exact (weight L w).add_mem hx ((weight L w).smul_mem _ h)

def LieStable (L : Submodule K (Operators K V)) (U : Submodule K V) : Prop :=
  ∀ x ∈ U, ∀ f ∈ L, f x ∈ U

theorem cutStable {U : Submodule K V} (st : LieStable L U) (he : e ∉ U)
    (neq : a ≠ a⁻¹) (norm : normalized a p e L) :
    LieStable L (U ⊓ LinearMap.ker p) := by
  intro x hx f hf
  obtain ⟨xu,xp⟩ := hx
  refine ⟨st x xu f hf, ?_⟩
  have h := st x xu _ (comm neq norm hf)
  have px : p x = 0 := xp
  have hs : p (f x) • e ∈ U := by simpa [px] using h
  change p (f x) = 0
  by_contra hn
  have z := U.smul_mem (p (f x))⁻¹ hs
  rw [inv_smul_smul₀ hn] at z
  exact he z

theorem cutWeight {U : Submodule K V} (st : LieStable L U)
    (zero : U ⊓ LinearMap.ker p = ⊥) {x : V} (hx : x ∈ U) (nz : p x ≠ 0) :
    x ∈ weight L (fun f => p (f x) / p x) := by
  intro f hf
  have h : f x - (p (f x) / p x) • x ∈ U ⊓ LinearMap.ker p := by
    refine ⟨U.sub_mem (st x hx f hf) (U.smul_mem _ hx), ?_⟩
    change p (f x - (p (f x) / p x) • x) = 0
    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ nz, sub_self]
  rw [zero] at h
  exact sub_eq_zero.mp h

theorem minimal [FiniteDimensional K V] {U : Submodule K V}
    (st : LieStable L U) (ne : U ≠ ⊥) :
    ∃ P : Submodule K V, P ≤ U ∧ LieStable L P ∧ P ≠ ⊥ ∧
      ∀ T : Submodule K V, T < P → LieStable L T → T = ⊥ := by
  classical
  have ex : ∃ r : ℕ, ∃ P : Submodule K V,
      P ≤ U ∧ LieStable L P ∧ P ≠ ⊥ ∧ Module.finrank K P = r :=
    ⟨_, U, le_rfl, st, ne, rfl⟩
  obtain ⟨P, sub, hP, nz, eq⟩ := Nat.find_spec ex
  refine ⟨P, sub, hP, nz, ?_⟩
  intro T lt hT
  by_contra h0
  have sm := Submodule.finrank_lt_finrank_of_lt lt
  rw [eq] at sm
  exact Nat.find_min ex sm ⟨T, le_trans lt.le sub, hT, h0, rfl⟩

end OrbitCo