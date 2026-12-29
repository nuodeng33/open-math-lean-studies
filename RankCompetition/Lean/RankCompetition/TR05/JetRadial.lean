module

public import RankCompetition.TR05.JetAdvance

/-!
An external block of any length contributes a full set of radial coefficients modulo any fixed space with enough room.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open Polynomial RankCompetition.TR05.Group
variable {K Q D : Type} [Fintype Q] [NormedAddCommGroup D] [NormedSpace ℝ D]
    [FiniteDimensional ℝ D]

omit [Fintype Q] in
theorem bend (H : Chart K Q) (p : K → ℝ[X]) (k : ℕ) (x : K → ℝ) :
    ∃ f : K → ℝ[X], (∀ i ∈ range k, term (basePoly H.mask f) i = term (basePoly H.mask p) i) ∧
      rolling (basePoly H.mask f) 1 0 = H.val x := by
  let f (j : K) := p j + X^k * C (x j - (p j).eval 1)
  have he (j : K) : red k (f j) = red k (p j) := by
    rw [red_eq]
    exact ⟨C (x j - (p j).eval 1),by unfold f; ring⟩
  refine ⟨f,?_,?_⟩
  · intro i hi
    funext q
    have h : red k (basePoly H.mask f q) = red k (basePoly H.mask p q) := by
      simp only [basePoly,map_prod,he]
    have hg := X_pow_dvd_iff.mp (red_eq.mp h) i (mem_range.mp hi)
    rw [coeff_sub] at hg
    exact sub_eq_zero.mp hg
  funext q
  rw [rolling_eval]
  simp [basePoly,eval_prod,f,Chart.val,Chart.m]

omit [Fintype Q] in
theorem turn (H : Chart K Q) (f : K → ℝ[X]) (t : ℝ) :
    term (basePoly H.mask (fun j => taylor t (f j))) = rolling (basePoly H.mask f) t := by
  funext i q
  have h := map_prod (taylorAlgHom t) f (H.mask q)
  exact congrArg (fun v : ℝ[X] => v.coeff i) h.symm

theorem free_block (H : Chart K Q) {T : D →ₗ[ℝ] (Q → ℝ)} (ht : Function.Injective T)
    (m : ℕ) (hd : finrank ℝ D + m ≤ Fintype.card Q) :
    ∃ f : K → ℝ[X], Apart T (range m) (term (basePoly H.mask f)) := by
  induction m with
  | zero =>
    refine ⟨0,apart_iff.mpr ?_⟩
    intro u c hu
    simp only [range_zero,sum_empty,add_zero] at hu
    exact ⟨ht (hu.trans (map_zero _).symm),by simp⟩
  | succ m ih =>
    obtain ⟨p,hp⟩ := ih (by omega)
    let A := adjoin T (range m) (term (basePoly H.mask p))
    obtain ⟨x,hx⟩ : ∃ x, H.val x ∉ A.range := by
      by_contra! h
      have hh : Submodule.span ℝ (Set.range H.val) ≤ A.range :=
        Submodule.span_le.mpr (Set.range_subset_iff.mpr h)
      rw [H.spans] at hh
      have hc := A.finrank_range_le
      rw [top_le_iff.mp hh,finrank_top,finrank_prod,finrank_pi,finrank_pi,
        Fintype.card_coe,card_range] at hc
      omega
    obtain ⟨f,he,hf⟩ := bend H p m x
    have ho : rolling (basePoly H.mask f) 1 0 ∉
        (adjoin T (range m) (term (basePoly H.mask f))).range := by
      rw [adjoin_congr T he,hf]
      exact hx
    obtain ⟨t,ht⟩ := slide_advance (hp.congr he) ho
    exact ⟨fun j => taylor t (f j), by rw [turn];exact ht⟩

end RankCompetition.TR05.Jet
