import GateFree
namespace Gate
open Module
variable {K L V : Type*} [Field K] [AddCommGroup L] [Module K L]
  [AddCommGroup V] [Module K V] [FiniteDimensional K L]

variable {E F X Y : Type*} [AddCommGroup E] [Module K E]
  [AddCommGroup F] [Module K F] [AddCommGroup X] [Module K X]
  [AddCommGroup Y] [Module K Y]

/-- A filtered linear lifting problem. The test and lift spaces can be infinite. -/
structure Data (K L V E F X Y : Type*) [Field K]
    [AddCommGroup L] [Module K L] [AddCommGroup V] [Module K V]
    [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y] where
  input : L →ₗ[K] E
  side : F →ₗ[K] E
  face : X →ₗ[K] Y
  readout : Y →ₗ[K] V
  base : Submodule K Y
  probe : ℕ → Submodule K F
  lift : ℕ → Submodule K X
  nested : Monotone probe
  deeper : Monotone lift
  zeroLevel : ∀ x ∈ lift 0, face x ∈ base → readout (face x) = 0
  covers : ∀ l, ∃ n, input l ∈ (probe n).map side

namespace Data
variable (D : Data K L V E F X Y) {R : L →ₗ[K] V} {c : ℕ → ℕ}

def front (n : ℕ) := ((D.probe n).map D.side).comap D.input
def back (n : ℕ) := (((D.lift n).map D.face) ⊓ D.base).map D.readout

def Square (R : L →ₗ[K] V) : Prop :=
  ∃ (M : E →ₗ[K] Y) (N : F →ₗ[K] X),
    (∀ y, D.face (N y) = M (D.side y)) ∧
    (∀ n y, y ∈ D.probe n → N y ∈ D.lift n) ∧
    (∀ l, M (D.input l) ∈ D.base) ∧
    (∀ l, D.readout (M (D.input l)) = R l)

omit [FiniteDimensional K L] in
theorem flags : Flags D.front D.back := by
  refine ⟨?_,?_,?_,D.covers⟩
  · intro i j hij
    exact Submodule.comap_mono (Submodule.map_mono (D.nested hij))
  · intro i j hij
    exact Submodule.map_mono (inf_le_inf_right _ (Submodule.map_mono (D.deeper hij)))
  apply le_antisymm _ bot_le
  intro v hv
  obtain ⟨y,hy,rfl⟩ := Submodule.mem_map.mp hv
  obtain ⟨x,hx,rfl⟩ := Submodule.mem_map.mp hy.1
  exact D.zeroLevel _ hx hy.2

omit [FiniteDimensional K L] in
theorem forced (h : D.Square R) : ∀ i, ∀ l ∈ D.front i, R l ∈ D.back i := by
  obtain ⟨M,N,eq,fil,hb,hr⟩ := h
  intro i l hl
  obtain ⟨y,hy,hey⟩ := Submodule.mem_map.mp hl
  exact Submodule.mem_map.mpr ⟨_,⟨Submodule.mem_map.mpr
    ⟨N y,fil i y hy,(eq y).trans (congrArg M hey)⟩,hb l⟩,hr l⟩

omit [FiniteDimensional K L] in
theorem assembled {n : ℕ} (p : Plan D.front D.back c R n) : D.Square R := by
  induction p with
  | empty =>
    refine ⟨0,0,?_,?_,?_,?_⟩
    · intro y
      exact map_zero D.face
    · intro i y _
      exact (D.lift i).zero_mem
    · intro _
      exact D.base.zero_mem
    · intro _
      exact map_zero D.readout
  | @step c s R n f u hs van out _ ih =>
    obtain ⟨M,N,eq,fil,hb,hr⟩ := ih
    obtain ⟨y,hy,rfl⟩ := Submodule.mem_map.mp out
    obtain ⟨x,hx,rfl⟩ := Submodule.mem_map.mp hy.1
    obtain ⟨g,hg,hz⟩ := extendThrough D.input ((D.probe (s-1)).map D.side) f van
    refine ⟨M + g.smulRight (D.face x), N + (g.comp D.side).smulRight x,?_,?_,?_,?_⟩
    · intro z
      rw [LinearMap.add_apply,LinearMap.smulRight_apply,map_add,map_smul,eq]
      rfl
    · intro i z hzi
      rw [LinearMap.add_apply,LinearMap.smulRight_apply,LinearMap.comp_apply]
      apply (D.lift i).add_mem (fil i z hzi)
      rcases le_or_gt s i with hsi | hsi
      · exact (D.lift i).smul_mem _ (D.deeper hsi hx)
      have hp := D.nested (show i ≤ s-1 by omega) hzi
      rw [hz _ (Submodule.mem_map.mpr ⟨_,hp,rfl⟩),zero_smul]
      exact (D.lift i).zero_mem
    · intro l
      exact D.base.add_mem (hb l) (D.base.smul_mem _ hy.2)
    intro l
    rw [LinearMap.add_apply,LinearMap.smulRight_apply,map_add,map_smul,hr,hg]
    rfl

theorem exactLift :
    D.Square R ↔ Plan D.front D.back (fun i => i * finrank K L) R (width R) := by
  constructor
  · intro h
    exact solve D.flags (fun _ _ hi => Nat.mul_le_mul_right _ hi) (uncapped (D.forced h))
  exact D.assembled

end Data
end Gate
