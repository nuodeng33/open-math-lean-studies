import MatchGatePattern
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.RankNullity

namespace MatchGate
universe u
variable {ι : Type*} {K : Type u} [Field K] {E : Type*} [AddCommGroup E] [Module K E]
    [DecidableEq ι]

def Detects (s : Finset ι) (v : ι → E →ₗ[K] K) : Prop :=
  ∀ x, (∀ i ∈ s, v i x = 0) → x = 0

def PairRow (s : Finset ι) (v : ι → E →ₗ[K] K) (i j : ι) : Prop :=
  ∃ x, ∀ a ∈ s, v a x = (if a=i then 1 else 0)+(if a=j then 1 else 0)

theorem ker_bound [FiniteDimensional K E] (w : E →ₗ[K] K) :
    Module.finrank K E ≤ Module.finrank K (LinearMap.ker w) + 1 := by
  have hk := w.finrank_range_add_finrank_ker
  have hr := w.range.finrank_le
  rw [Module.finrank_self] at hr
  omega

theorem detects_on_ker {s : Finset ι} {v : ι → E →ₗ[K] K}
    {i j : ι} (hv : Detects s v) (hij : i ≠ j) (h : ¬ PairRow s v i j) :
    Detects ((s.erase i).erase j)
      (fun a => (v a).comp (LinearMap.ker (v i-v j)).subtype) := by
  intro x hx
  have he : v i x.val = v j x.val := sub_eq_zero.mp x.property
  have hh (a : ι) (ha : a ∈ s) (hi : a ≠ i) (hj : a ≠ j) : v a x.val = 0 :=
    hx a (by simp [ha,hi,hj])
  by_cases hz : v i x.val = 0
  · apply Subtype.ext
    apply hv
    intro a ha
    by_cases hi : a = i
    · exact hi.symm ▸ hz
    by_cases hj : a = j
    · rw [hj,← he,hz]
    exact hh a ha hi hj
  exfalso
  apply h
  refine ⟨(v i x.val)⁻¹ • x.val, ?_⟩
  intro a ha
  rw [map_smul,smul_eq_mul]
  by_cases hi : a = i
  · rw [hi]; simp [hij,hz]
  by_cases hj : a = j
  · rw [hj,← he]; simp [Ne.symm hij,hz]
  simp [hh a ha hi hj,hi,hj]

theorem detects_two [FiniteDimensional K E] {s : Finset ι} {v : ι → E →ₗ[K] K}
    (hv : Detects s v) (hc : s.card = 2) (hd : 2 ≤ Module.finrank K E) :
    ∃ x, Gate s (fun a => v a x) := by
  obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp hc
  have hk := ker_bound (v j)
  obtain ⟨x,hx⟩ := (Module.finrank_pos_iff_exists_ne_zero (R:=K)
    (M:=LinearMap.ker (v j))).mp (by omega)
  refine ⟨x.val,two hij ?_⟩
  intro he
  have hj : v j x.val = 0 := x.property
  apply hx
  apply Subtype.ext
  apply hv
  intro a ha
  simp only [Finset.mem_insert,Finset.mem_singleton] at ha
  rcases ha with rfl|rfl
  · exact he.trans hj
  · exact hj

end MatchGate
