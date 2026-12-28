module

public import FixedAPrinciple
public import AQuadricTransfer.RealCount
public import ARealIndexLocal.ActualSaddles
public import AResultantRegular.Generic
public import Ch2AffineStationaryCount

@[expose] public section

/-! The first three labels are κ, a, b in that order. The remaining labels
are S₀ through S₁₄ and R₀ through R₁₅. The same generic slice works for
the count, real nondegeneracy, both index formulas and the saddle bounds. -/
namespace MultiplicationBudget.FixedA
open AQuadric AQuadricParam AQuadricTransfer AResultant.Generic ARealIndexLocal
open scoped BigOperators
noncomputable section

set_option maxRecDepth 6000
set_option maxHeartbeats 1400000

abbrev Remaining := Fin 15 ⊕ Fin 16

def Conclusions (d : Input ℝ) : Prop :=
  d.General ∧
  Nat.card {p : Point ℂ // (mapInput (algebraMap ℝ ℂ) d).system p} = 22 ∧
  Nat.card {p : ℂ × ℂ × ℂ //
    (mapInput (algebraMap ℝ ℂ) d).stationary p.1 p.2.1 p.2.2} = 22 ∧
  (∀ u w l : ℝ, d.stationary u w l → d.hessian u l ≠ 0) ∧
  ((0 < d.disc →
    ∃ hfin : {p : ℝ × ℝ × ℝ | d.stationary p.1 p.2.1 p.2.2}.Finite,
      ∑ p ∈ hfin.toFinset, hessianSign d p = -4) ∧
   (d.disc < 0 → ∀ sg : ℝ, sg^2 = 1 →
    ∃ hfin : (diskStationarySet d sg).Finite,
      ∑ p ∈ hfin.toFinset, hessianSign d p = -1)) ∧
  ((0 < d.disc →
    ∃ hfin : {p : ℝ × ℝ × ℝ | isSaddle d p}.Finite, 4 ≤ hfin.toFinset.card) ∧
   (d.disc < 0 → ∀ sg : ℝ, sg^2 = 1 →
    ∃ hfin : (diskSaddleSet d sg).Finite, 1 ≤ hfin.toFinset.card))

theorem on_actual_open (d : Input ℝ) (hop : specialize d actualFullOpen ≠ 0) :
    Conclusions d := by
  have hG : d.General := (actual_principal_conditions d _ hop).1
  have hc := principal_nonzero_mapInput (algebraMap ℝ ℂ) d actualFullOpen hop
  refine ⟨hG, real_complexified_count d hop, Ch2AffineStationaryCount.affine_stationary_count _ hc,
    ?_, actual_hessian_indices d hop, actual_saddle_set_card_lower d hop⟩
  intro u w l stat
  exact (stationary_chart_data d hop (u,w,l) stat).2.2

/-- Existence is explicit for every assignment of the finite label arrays. -/
theorem actual_labels (x : Triple) (y : Remaining → ℝ) :
    ∃ d : Input ℝ, value d = Sum.elim x y ∧ d.κ = x 0 ∧ d.a = x 1 ∧ d.b = x 2 :=
  ⟨inputOfValue (Sum.elim x y), value_inputOfValue _, rfl, rfl, rfl⟩

/-- First choose a general triple with κ positive. For every such fixed
triple there is one principal open dense set of the other 31 labels. -/
theorem fixed_triple :
    ∃ G : MvPolynomial (Fin 3) ℝ, General G ∧
    ∀ x ∈ Good G, ∃ Q : MvPolynomial Remaining ℝ, Q ≠ 0 ∧
      IsOpen {y | MvPolynomial.eval y Q ≠ 0} ∧ Dense {y | MvPolynomial.eval y Q ≠ 0} ∧
      ∀ y : Remaining → ℝ, MvPolynomial.eval y Q ≠ 0 →
        (∃ d : Input ℝ, value d = Sum.elim x y ∧ d.κ = x 0 ∧ d.a = x 1 ∧ d.b = x 2) ∧
        ∀ d : Input ℝ, value d = Sum.elim x y →
          0 < d.κ ∧ specialize d actualFullOpen ≠ 0 ∧ Conclusions d := by
  obtain ⟨G,hG,slices⟩ := fixed_general (τ := Remaining) actualFullOpen actualFullOpen_ne
  refine ⟨G,hG,?_⟩
  intro x hx
  obtain ⟨Q,hQ,op,dense,eq⟩ := slices x hx
  refine ⟨Q,hQ,op,dense,?_⟩
  intro y hy
  refine ⟨actual_labels x y,?_⟩
  intro d hd
  have hk : d.κ = x 0 := congrFun hd (.inl 0)
  have hop : specialize d actualFullOpen ≠ 0 := by
    rw [specialize,hd,← eq]
    exact hy
  exact ⟨by rw [hk]; exact hx.2,hop,on_actual_open d hop⟩

#print axioms MultiplicationBudget.FixedA.on_actual_open
#print axioms MultiplicationBudget.FixedA.actual_labels
#print axioms MultiplicationBudget.FixedA.fixed_triple
end
end MultiplicationBudget.FixedA
