import TwinRowsCrossing

namespace TwinRows

open Finset Function Filter Topology
open scoped Classical

variable {P I J H : Type*} [AddCommGroup H] [Module ℝ H]
  (f : P → H →ₗ[ℝ] ℝ) (a : P → ℝ)

noncomputable def read (z : H) (i : P) := a i + f i z

theorem along (z v : H) (i : P) (t : ℝ) :
    read f a (z + t • v) i = read f a z i + t * f i v := by
  simp [read,add_assoc]

def allowed (z : H) : Prop := ∀ i, Int.fract (read f a z i) ≠ 0
def valid : Prop := ∀ i, f i = 0 → Int.fract (a i) ≠ 0

def flat [Fintype P] : Prop := ∀ z z', allowed f a z → allowed f a z' →
  (∑ i, Int.fract (read f a z i)) = ∑ i, Int.fract (read f a z' i)

theorem stable_others (S : Finset P) {z : H}
    (hz : ∀ i ∈ S, Int.fract (read f a z i) ≠ 0) (v : H) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ i ∈ S, Int.fract (read f a (z + t • v) i) ≠ 0 := by
  apply (eventually_all_finite S.finite_toSet).mpr
  intro i hi
  filter_upwards [near (hz i hi) (f i v)] with t ht
  rw [along]
  exact ht.2

end TwinRows
