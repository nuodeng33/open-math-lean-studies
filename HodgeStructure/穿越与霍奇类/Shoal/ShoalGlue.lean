import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.Algebra.Module.Pi
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace LocalArity
open Finset
noncomputable section
variable {ι R : Type*} [CommRing R] {r : ℕ}

def fits (S : Finset ι) (t : ι → R) : Prop := ∀ i, i ∉ S → t i = 0

def localRows (K : Submodule R (ι → R)) (r : ℕ) :=
  Submodule.span R {v | v ∈ K ∧ ∃ S : Finset ι, S.card ≤ r ∧ fits S v}

def redundant (K : Submodule R (ι → R)) (r : ℕ) : Prop :=
  ∀ M : Ideal R, M.IsMaximal → ∀ S : Finset ι, r < S.card →
    ∃ u ∈ K, fits S u ∧ ∃ i ∈ S, u i ∉ M

theorem glue {K : Submodule R (ι → R)} {v : ι → R}
    (h : ∀ M : Ideal R, M.IsMaximal → ∃ a ∉ M, a • v ∈ K) : v ∈ K := by
  let I : Ideal R := K.comap (LinearMap.toSpanSingleton R (ι → R) v)
  have ht : I = ⊤ := by
    by_contra hnt
    obtain ⟨M,hM,hs⟩ := Ideal.exists_le_maximal I hnt
    obtain ⟨a,ha,hv⟩ := h M hM
    exact ha (hs (show a ∈ I from hv))
  have hv : (1:R) • v ∈ K := (Ideal.eq_top_iff_one I).mp ht
  rwa [one_smul] at hv

theorem row_reduce {K : Submodule R (ι → R)} (h : redundant K r)
    (T : Finset ι) (v : ι → R) (hv : v ∈ K) (hf : fits T v) :
    v ∈ localRows K (r+1) := by
  classical
  induction T using Finset.strongInductionOn generalizing v with
  | _ T ih =>
    by_cases hc : T.card ≤ r + 1
    · exact Submodule.subset_span ⟨hv,T,hc,hf⟩
    obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
    apply glue
    intro M hM
    obtain ⟨u,hu,fu,i,hi,hn⟩ := h M hM (T.erase j) (by rw [card_erase_of_mem hj]; omega)
    have bu := ih _ (erase_ssubset hj) u hu fu
    have bv : fits (T.erase i) (u i • v - v i • u) := by
      intro k hk
      simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      by_cases he : k = i
      · rw [he,mul_comm,sub_self]
      have hkt : k ∉ T := fun hk' => hk (mem_erase.mpr ⟨he,hk'⟩)
      rw [hf _ hkt,fu _ (fun e => hkt (mem_of_mem_erase e)),mul_zero,mul_zero,sub_self]
    have diff := ih _ (erase_ssubset (mem_of_mem_erase hi)) _
      (K.sub_mem (K.smul_mem (u i) hv) (K.smul_mem (v i) hu)) bv
    exact ⟨u i,hn,sub_add_cancel (u i • v) (v i • u) ▸
      (localRows K (r+1)).add_mem diff ((localRows K (r+1)).smul_mem (v i) bu)⟩

theorem short_rows [Fintype ι] {K : Submodule R (ι → R)} (h : redundant K r) :
    localRows K (r+1) = K := by
  refine le_antisymm (Submodule.span_le.mpr fun _ h' => h'.1) ?_
  intro v hv
  exact row_reduce h univ v hv fun i hi => (hi (mem_univ i)).elim

end
end LocalArity
