module

public import O5LieAsymptotic
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section

/-! A finite polynomial observation tensor either vanishes on a right
neighborhood or has a common nonzero leading coefficient. -/
open Filter Set MvPolynomial
open scoped Topology
namespace MAIS.O5Lie
noncomputable section
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem finite_output_dichotomy (F : ι → MvPolynomial ι ℝ)
    (x : ℝ → ι → ℝ) (Q : κ → MvPolynomial ι ℝ) {η : ℝ} (hη : 0 < η)
    (hc : ContinuousOn x (Icc 0 η))
    (hd : ∀ t ∈ Ioc 0 η, ∀ i,
      HasDerivAt (fun s => x s i) (MvPolynomial.eval (x t) (F i)) t) :
    (∀ᶠ t : ℝ in 𝓝[>] 0, (fun i => MvPolynomial.eval (x t) (Q i)) = 0) ∨
    ∃ (n : ℕ) (U : κ → ℝ), U ≠ 0 ∧
      Tendsto (fun t i => MvPolynomial.eval (x t) (Q i) / t^n) (𝓝[>] 0) (𝓝 U) := by
  classical
  let f (i : κ) (n : ℕ) (t : ℝ) : ℝ := MvPolynomial.eval (x t) (jet F (Q i) n)
  by_cases hz : ∀ (n : ℕ) (i : κ), f i n 0 = 0
  · apply Or.inl
    have h (i : κ) : ∀ᶠ t : ℝ in 𝓝[>] 0, MvPolynomial.eval (x t) (Q i) = 0 := by
      obtain ⟨n,hn⟩ := zero_of_finite_jet F x (Q i) hη hc hd
      obtain ⟨δ,hδ,h⟩ := hn (fun j _ => hz j i)
      exact mem_of_superset (Ioo_mem_nhdsGT hδ) fun t ht => h t ⟨ht.1.le,ht.2.le⟩
    filter_upwards [eventually_all.mpr h] with t ht
    exact funext ht
  · apply Or.inr
    have hex : ∃ (n : ℕ), ∃ i : κ, f i n 0 ≠ 0 := by simpa only [not_forall] using hz
    let n := Nat.find hex
    have hlow (j : ℕ) (hj : j < n) (i : κ) : f i j 0 = 0 := by
      by_contra hn
      exact (Nat.find_min hex hj) ⟨i,hn⟩
    let U : κ → ℝ := fun i => f i n 0 / (n.factorial:ℝ)
    have hU : U ≠ 0 := by
      obtain ⟨i,hi⟩ := Nat.find_spec hex
      intro hu
      have h := congrFun hu i
      change f i n 0 / (n.factorial:ℝ) = 0 at h
      have hd : (n.factorial:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      exact hi ((div_eq_zero_iff.mp h).resolve_right hd)
    refine ⟨n,U,hU,tendsto_pi_nhds.mpr (fun i => ?_)⟩
    have hc' (j : ℕ) : Tendsto (f i j) (𝓝[>] (0:ℝ)) (𝓝 (f i j 0)) := by
      have hC := (continuous_eval_poly (jet F (Q i) j)).continuousOn.comp hc (mapsTo_univ _ _)
      apply (hC 0 ⟨le_rfl,hη.le⟩).tendsto.mono_left
      apply nhdsWithin_le_of_mem
      exact mem_of_superset (Ioo_mem_nhdsGT hη) fun _ h => ⟨h.1.le,h.2.le⟩
    have hD (j : ℕ) : ∀ᶠ t : ℝ in 𝓝[>] 0, HasDerivAt (f i j) (f i (j+1) t) t :=
      mem_of_superset (Ioo_mem_nhdsGT hη)
        (fun t ht => jet_chain_rule F x (Q i) j (hd t ⟨ht.1,ht.2.le⟩))
    exact finite_jet_leading_coefficient n (f i) hc' hD (fun j hj => hlow j hj i)

end
end MAIS.O5Lie
#print axioms MAIS.O5Lie.finite_output_dichotomy
