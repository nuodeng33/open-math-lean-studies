import OrbitCoAd
import Mathlib.LinearAlgebra.Dual.Lemmas

namespace OrbitCo

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
variable {L : Submodule K (Operators K V)} {e : V} {p : V →ₗ[K] K}

def along (p : V →ₗ[K] K) (e : V) (L : Submodule K (Operators K V)) :
    Submodule K V where
  carrier := {v | lower p e v ∈ L}
  zero_mem' := by
    change lower p e 0 ∈ L
    simp [lower]
  add_mem' := by
    intro x y hx hy
    have h : lower p e (x+y) = lower p e x + lower p e y := by
      ext z
      simp [lower]
      module
    change lower p e (x+y) ∈ L
    rw [h]
    exact L.add_mem hx hy
  smul_mem' := by
    intro c x hx
    have h : lower p e (c • x) = c • lower p e x := by
      ext z
      simp [lower]
      module
    change lower p e (c • x) ∈ L
    rw [h]
    exact L.smul_mem c hx

variable {a : K} [CharZero K]

theorem allLower (hp : p e = 1) (neq : a ≠ a⁻¹) (norm : normalized a p e L)
    (br : brackets L) (irr : acts L) (x : V) : lower p e x ∈ L := by
  have toCol : ∀ A ∈ L, A e ∈ along p e L :=
    fun A hA => (block hp neq norm A hA).1
  have mark : e ∈ along p e L := by
    change lower p e e ∈ L
    simp [lower,hp]
  have stable : ∀ y ∈ along p e L, ∀ A ∈ L, A y ∈ along p e L := by
    intro y hy A hA
    have hx : lower p e y ∈ L := hy
    have eq : A y = (A * lower p e y - lower p e y * A) e
        + p (A e) • (y - p y • e) + p y • A e := by
      simp [lower, hp]
    rw [eq]
    exact (along p e L).add_mem ((along p e L).add_mem
      (toCol _ (br A hA _ hx)) ((along p e L).smul_mem _ ((along p e L).sub_mem hy
      ((along p e L).smul_mem _ mark)))) ((along p e L).smul_mem _ (toCol A hA))
  have all : along p e L = ⊤ := by
    rcases irr _ stable with h | h
    · rw [h] at mark
      have hz : e = 0 := mark
      simp [hz] at hp
    · exact h
  change x ∈ along p e L
  rw [all]
  exact Submodule.mem_top

def below (p : V →ₗ[K] K) (L : Submodule K (Operators K V)) : Submodule K V where
  carrier := {x | p x = 0 ∧ ∀ A ∈ L, p (A x) = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    exact ⟨by rw [map_add, hx.1, hy.1, zero_add],
      fun A hA => by rw [map_add, map_add, hx.2 A hA, hy.2 A hA, zero_add]⟩
  smul_mem' := by
    intro c x hx
    exact ⟨by rw [map_smul, hx.1, smul_zero],
      fun A hA => by rw [map_smul, map_smul, hx.2 A hA, smul_zero]⟩

theorem noBelow (hp : p e = 1) (neq : a ≠ a⁻¹) (norm : normalized a p e L)
    (br : brackets L) (irr : acts L) : below p L = ⊥ := by
  have stable : ∀ y ∈ below p L, ∀ A ∈ L, A y ∈ below p L := by
    intro y hy A hA
    change p y = 0 ∧ ∀ C ∈ L, p (C y) = 0 at hy
    refine ⟨hy.2 A hA, ?_⟩
    intro B hB
    have hm := hy.2 _ (br _ (block hp neq norm B hB).2 A hA)
    simpa [upper, hp, hy.1, hy.2 A hA, hy.2 B hB] using hm
  rcases irr _ stable with h | h
  · exact h
  have t : e ∈ below p L := by rw [h]; exact Submodule.mem_top
  have u : p e = 0 := t.1
  rw [hp] at u
  exact False.elim (one_ne_zero u)

end OrbitCo