import ParitySingleOrtho
import ParitySingleNonparallel

/-! The physical far-band same-sign alternative is null once its exact
two-step map is adapted. This theorem says nothing about the near band. -/
noncomputable section
namespace MAIS.CoinLine.Parity.SingleTail
open Finset Filter Mixed MeasureTheory
open scoped Topology
attribute [local irreducible] live
attribute [local instance] netHaar

theorem independent_live_insert {U : Hidden} {t : Site} (ht : g U t = 0)
    (htop : ∃ i : Site, c i=L ∧ 0<g U i) :
    let F := live L U
    let G := insert t F
    gradient0 F ≠ 0 ∧ gradient0 G ≠ 0 ∧
      (∀ s : ℝ, gradient0 G ≠ s • gradient0 F) ∧
      (∀ s : ℝ, gradient0 F ≠ s • gradient0 G) := by
  let F := live L U
  let G := insert t F
  have ht' : t ∉ F := by unfold F;rw [mem_live,ht];exact lt_irrefl _
  have hF : gradient0 F ≠ 0 := fun h => no_parallel_strict_top ht htop 0 (by simpa using h)
  have hcoeff : coeff0 t ≠ 0 := by
    unfold coeff0
    have hw := weight_pos input.2.2.1 input.2.2.2.1.le t
    have hlabel : label t ≠ 0 := by
      intro h
      have hh := abs_label t
      rw [h,abs_zero] at hh
      norm_num at hh
    exact mul_ne_zero (by positivity) hlabel
  have hx : headVec t ≠ 0 := by intro h;have h1 := congrArg Prod.fst h;norm_num [headVec] at h1
  have h1 (b : ℝ) : gradient0 G ≠ b • gradient0 F := by
    intro h
    have hcov : coeff0 t • headVec t = (b-1) • gradient0 F := by
      rw [sub_smul,one_smul]
      apply eq_sub_iff_add_eq.mpr
      rw [add_comm,←h]
      exact (insert_grad ht').symm
    have hb : b-1 ≠ 0 := by
      intro h0
      rw [h0,zero_smul] at hcov
      exact (smul_ne_zero hcoeff hx) hcov
    have hh := congrArg (fun v : Hidden => (b-1)⁻¹ • v) hcov
    change (b-1)⁻¹ • (coeff0 t • headVec t) = (b-1)⁻¹ • ((b-1) • gradient0 F) at hh
    rw [smul_smul,smul_smul,inv_mul_cancel₀ hb,one_smul] at hh
    exact no_parallel_strict_top ht htop ((b-1)⁻¹*coeff0 t) hh.symm
  have hG : gradient0 G ≠ 0 := fun h => h1 0 (by simpa using h)
  refine ⟨hF,hG,h1,?_⟩
  intro b h
  have hb : b ≠ 0 := fun hb => hF (by simpa [hb] using h)
  apply h1 b⁻¹
  rw [h,smul_smul,inv_mul_cancel₀ hb,one_smul]

theorem ae_same_far_impossible {η : ℝ} (he : 0 < η) (he' : η ≤ ηA) :
    ∀ᵐ S : State ∂volume, ∀ U, VisibleEnd η S U → energy (unpack S) ≤ 47/η →
      ∀ t : Site, g U t = 0 → (∀ j, j ≠ t → g U j ≠ 0) →
      ((0 < normal (live L U) t ∧ 0 < normal (insert t (live L U)) t) ∨
        (normal (live L U) t < 0 ∧ normal (insert t (live L U)) t < 0)) →
      (2-limitQ η U)^2 ≤ 16000000*η^2 := by
  filter_upwards [ae_same_neutral_or_exact_two_period he he',no_two_periodic_of_trap η]
    with S H havoid U hv hE t ht huniq hsame
  rcases H U hv hE t ht huniq hsame with h|h
  · exact h
  by_contra! hfar
  let W : State := fun _ => (0,U)
  obtain ⟨_,_,_,ha,hu⟩ := hv.1
  have hW : Tendsto (fun n => Z η n S) atTop (𝓝 W) := by
    apply tendsto_pi_nhds.mpr
    intro j
    rw [Subsingleton.elim j (0:Fin 1)]
    exact ha.prodMk_nhds hu
  have htop := hv.2.2.2.2.2.2.2.2 hE
  have hu0 : U ≠ 0 := by
    intro hz
    obtain ⟨i,_,hi⟩ := htop
    simp [hz,g,gate] at hi
  have hq : 0 < limitQ η U-1 := by
    have hpos : 0 < 1/((256:ℝ)*L^2) := by norm_num [L]
    exact hpos.trans hv.2.2.2.2.2.1
  have hq' : limitQ η U-1 < 1 := hv.2.2.2.2.2.2.1
  have hbal : balanced U := hv.2.2.1
  obtain ⟨h0,h1,h01,h10⟩ := independent_live_insert ht htop
  have hM : Frozen.Admits (live L U) (u W) := admits_live U
  have hN : Frozen.Admits (insert t (live L U)) (u W) := admits_insert_tie ht
  exact havoid W hW (by
    rcases h with H|H
    · exact ⟨(live L U,insert t (live L U)),H,
        physical_trap_of_independent he (show a W=0 from rfl) hM hN hbal hu0 h0 h01 hq hq' hfar⟩
    · exact ⟨(insert t (live L U),live L U),H,
        physical_trap_of_independent he (show a W=0 from rfl) hN hM hbal hu0 h1 h10 hq hq' hfar⟩)

#print axioms independent_live_insert
#print axioms ae_same_far_impossible
end MAIS.CoinLine.Parity.SingleTail
