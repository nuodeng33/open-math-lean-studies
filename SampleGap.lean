module

public import SampleTest
public import FullLaw

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology
open scoped RealInnerProductSpace
namespace Dictionary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m : ℕ} {U : Dict E m} {y : E} {z : Code m} {lam : ℝ}

namespace Samples
open scoped Classical
variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {A J : Finset (Dir E)} {N : ℕ}

open ProbabilityTheory
open scoped NNReal
variable [IsProbabilityMeasure μ] {B g η : ℝ} 


section 
variable [FiniteDimensional ℝ E] [Nonempty (Dir E)] [NeZero m] {ε₀ ε : ℝ}

/-- The certificate is extracted from a single finite grid test:
    the minimum over its flagged points (or one if there are none). -/
theorem certified_gap (hl : 0 < lam) (hm : Moment μ) (V : Dict E m) (hε : ε₀ < ε)
    (S : Scheme lam μ m) (ho : ∀ U, Optimal lam μ U → Recovers V U ε₀)
    {W : Dict E m} (hw : Optimal lam μ W) :
    ∃ g > (0 : ℝ), (g = 1 ∨ ∃ l, 1 ≤ l ∧ ∃ P ∈ S.D l, ∃ Q ∈ S.D l,
      g = S.costAt l P - 2*tau l - (S.costAt l Q + tau l)) ∧
      ∀ U, ¬ Recovers V U ε → objective lam μ W + g ≤ objective lam μ U := by
  let G := S.grid hm hl
  let s := recoverScore V ε₀
  have hr := (recover_full hl hm S V ε₀).mp ho
  have hp := (to_test hl hm S s).mpr hr
  obtain ⟨j,hj⟩ := exists_nat_gt (1/(ε-ε₀))
  have hj0 : 0 < (j:ℝ) := lt_trans (by exact one_div_pos.mpr (sub_pos.mpr hε)) hj
  have hj' : 1/(j:ℝ) < ε-ε₀ := (div_lt_iff₀ hj0).mpr (by
    rw [mul_comm]; exact (div_lt_iff₀ (sub_pos.mpr hε)).mp hj)
  obtain ⟨l,hl',ht⟩ := hp j (show 0 < j by exact_mod_cast hj0)
  let A := (G.D l).filter fun P => 1/(j:ℝ) - G.ρ l ≤ s P
  have hc (U) (hn : ¬ Recovers V U ε) : ∃ P ∈ A, G.F' l P ≤ objective lam μ U + 2*tau l := by
    have hs : ε-ε₀ < s U := by
      by_contra! hh
      obtain ⟨τ,hτ⟩ := (least_le _ _ _).mp hh
      apply hn
      exact ⟨τ, fun i => by linarith [(most_le _ _ _).mp hτ i]⟩
    obtain ⟨P,hP,hd,hcost⟩ := G.exists_nearby l U
    have hdist := (recover_lip V ε₀).dist_le_mul U P
    rw [Real.dist_eq,NNReal.coe_one,one_mul] at hdist
    refine ⟨P,Finset.mem_filter.mpr ⟨hP,?_⟩,hcost⟩
    change |s U - s P| ≤ dist U P at hdist
    linarith [(abs_le.mp hdist).2]
  by_cases ha : A.Nonempty
  · obtain ⟨P,hP,hmin⟩ := A.exists_min_image (G.F' l) ha
    obtain ⟨Q,hQ,hminQ⟩ := Finset.exists_mem_eq_inf' (G.net_nonempty l) (G.F' l)
    have hq : G.L l = G.F' l Q := hminQ
    obtain ⟨hp',hps⟩ := Finset.mem_filter.mp hP
    refine ⟨G.F' l P - 2*tau l - (G.L l + tau l), sub_pos.mpr (ht P hp' hps),
      Or.inr ⟨l,hl',P,hp',Q,hQ,?_⟩,?_⟩
    · have he (X) : G.F' l X = S.costAt l X := (S.P l).discrete_formula lam X
      rw [hq,he,he]
    intro U hn
    obtain ⟨R,hR,hc'⟩ := hc U hn
    linarith [hmin R hR,(G.bracket l hw).2]
  exact ⟨1,one_pos,Or.inl rfl,fun U hn => (ha (by
    obtain ⟨P,hP,_⟩ := hc U hn
    exact ⟨P,hP⟩)).elim⟩
end

section
variable {n : ℕ} {ν : Measure (Ambient n)} [IsProbabilityMeasure ν]

theorem sample_recovery (hl : 0 < lam) (hm : Moment ν) (V W : Dict (Ambient n) m)
    (_hw : Optimal lam ν W) (ε : ℝ) (hg : 0 < g)
    (hgap : ∀ U, ¬ Recovers V U ε → objective lam ν W + g ≤ objective lam ν U)
    (he : 0 < η) (hee : η ≤ 1) (hb : 1 ≤ B)
    (ht : (∫ y, tail B y ∂ν) ≤ η*g/64) (hn : 0 < N)
    (hN : threshold B g (radius lam B g) η (n*m) ≤ N) :
    ∃ S : Set (Fin N → Ambient n), MeasurableSet S ∧ 1-η ≤ (draws ν N).real S ∧
      ∀ X ∈ S, (∀ U : Dict (Ambient n) m, |empirical lam X U - objective lam ν U| ≤ 21*g/64)
        ∧ (∀ U, Best lam X U → Recovers V U ε) := by
  have hb' := zero_lt_one.trans_le hb
  obtain ⟨D,hc,hd⟩ := dictionary_net n m (radius_pos hl hb' hg)
  obtain ⟨S,hs,hp,hd'⟩ := finite_net_test hl hn hb' hg he hee hm ht D hc hd hN
  refine ⟨S,hs,hp,fun X hx => ⟨hd' X hx,?_⟩⟩
  intro U hu
  by_contra hh
  linarith [hu W,hgap U hh,(abs_le.mp (hd' X hx U)).1,(abs_le.mp (hd' X hx W)).2]

end
#print axioms certified_gap
#print axioms sample_recovery
end Samples
end Dictionary
