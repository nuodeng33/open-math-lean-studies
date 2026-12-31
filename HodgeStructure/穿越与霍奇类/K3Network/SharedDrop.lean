import SharedForm
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

namespace KSShared
open Module
abbrev Dual (K : Type) [Field K] (q : ℕ) := Space K q →ₗ[K] K

namespace Rows
variable {K X : Type} [Field K] {m n d : ℕ}
variable (T : Rows K X m n d)

/-- On vanishing at all the other points, the row of forms on this fibre
factors through a space of dimension strictly below m.
This is the residual adjunction input, not a consequence of the raw matrices. -/
def Residual : Prop :=
  n ≤ m → ∀ z : Dual K m,
    (∀ i, i ≠ T.root → z.comp (T.left T.point i) = 0) →
    ∃ r, r < m ∧ ∃ P : Space K m →ₗ[K] Space K r,
      ∀ v, P v = 0 → ∀ x, z (T.left T.point T.root (T.right x T.root v)) = 0

def without : Dual K m →ₗ[K] ({i : Fin n // ¬i=T.root} → Dual K d) :=
  LinearMap.pi (fun i => LinearMap.lcomp K K (T.left T.point i.val))

theorem noKernel (hT : T.Residual) (hn : n ≤ m) (z : Dual K m)
    (hz : ∀ i, i ≠ T.root → z.comp (T.left T.point i) = 0) :
    z.comp (T.left T.point T.root) = 0 := by
  by_contra hroot
  obtain ⟨r,hr,P,hP⟩ := hT hn z hz
  have hp : Function.Injective P := by
    intro a b he
    by_contra h
    obtain ⟨x,hx⟩ := T.detect _ hroot (a-b) (sub_ne_zero.mpr h)
    exact hx (hP _ (by rw [map_sub,he,sub_self]) x)
  have hc := LinearMap.finrank_le_finrank_of_injective hp
  exact (Nat.not_le.mpr hr) (by simpa [Space] using hc)

theorem withoutInj (hT : T.Residual) (hn : n ≤ m) : Function.Injective T.without := by
  intro a b he
  let z := a-b
  have hz : ∀ i, i ≠ T.root → z.comp (T.left T.point i) = 0 := by
    intro i hi
    have h : T.without z = 0 := by simp [z,he]
    exact congrFun h ⟨i,hi⟩
  have hh : ∀ i, z.comp (T.left T.point i) = 0 := by
    intro i
    by_cases h : i=T.root
    · exact h.symm ▸ T.noKernel hT hn z hz
    · exact hz i h
  have zero : z=0 := by
    apply LinearMap.ext
    intro v
    change z v = 0
    have e := congrArg z (T.traceEq T.point v)
    rw [map_sum] at e
    rw [← e]
    exact Finset.sum_eq_zero fun i _ => LinearMap.congr_fun (hh i) _
  exact sub_eq_zero.mp zero

theorem drop (hT : T.Residual) (hm : 2 ≤ m) : m ≤ (n-1)*d := by
  by_cases hn : n ≤ m
  · have hi := LinearMap.finrank_le_finrank_of_injective (T.withoutInj hT hn)
    have hcard : Fintype.card {i : Fin n // ¬i=T.root} = n-1 := by
      rw [Fintype.card_subtype_compl]
      simp
    simpa [Dual,Space,Module.finrank_pi_fintype,Module.finrank_linearMap_self,hcard] using hi
  · have hc := T.cost
    have hd : 1 ≤ d := by
      by_contra he
      have hz : d=0 := by omega
      rw [hz,Nat.mul_zero] at hc
      omega
    exact Nat.le_trans (show m ≤ n-1 by omega)
      (by simpa using Nat.mul_le_mul_left (n-1) hd)

end Rows
end KSShared
