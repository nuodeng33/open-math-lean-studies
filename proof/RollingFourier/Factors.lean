module
public import RollingFourier.Retained

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open Finset MeasureTheory WeightedSinc OriginalOuter DiscreteFourier
noncomputable section

/-- A finite real-weighted probability law. Each original independent
factor may have its own finite index type. -/
structure Law where
  A : Type
  inst : Fintype A
  w : A → ℝ
  x : A → ℤ
  nonneg : ∀ i, 0 ≤ w i
  total : @Finset.sum A ℝ _ (@Finset.univ A inst) w = 1

attribute [instance] Law.inst

def Law.phi (p : Law) (t : ℝ) := WeightedSinc.fourier p.w p.x t

def Law.one : Law where
  A := Unit
  inst := inferInstance
  w := fun _ => 1
  x := fun _ => 0
  nonneg := fun _ => zero_le_one
  total := by simp

def Law.combine (p q : Law) : Law where
  A := p.A × q.A
  inst := inferInstance
  w := prodWeight p.w q.w
  x := fun i => p.x i.1 + q.x i.2
  nonneg := fun i => mul_nonneg (p.nonneg i.1) (q.nonneg i.2)
  total := prodWeight_total p.w q.w p.total q.total

def Law.repeat (p : Law) (h : ℕ) : Law where
  A := Fin h → p.A
  inst := inferInstance
  w := sampleWeight p.w h
  x := samples p.x h
  nonneg := sampleWeight_nonneg p.w h p.nonneg
  total := sampleWeight_total p.w h p.total

lemma Law.phi_one (t : ℝ) : Law.one.phi t = 1 := by
  unfold Law.phi WeightedSinc.fourier
  have hterm (i : Law.one.A) : tone (Law.one.x i) t = 1 := tone_zero t
  simp_rw [hterm,mul_one,← Complex.ofReal_sum,Law.one.total,Complex.ofReal_one]

lemma Law.phi_combine (p q : Law) (t : ℝ) :
    (p.combine q).phi t = p.phi t * q.phi t :=
  weighted_fourier_add p.w q.w p.x q.x t

lemma Law.phi_repeat (p : Law) (h : ℕ) (t : ℝ) :
    (p.repeat h).phi t = p.phi t ^ h := WeightedSinc.fourier_samples p.w p.x h t

/-- The other factors in the rolling integral can all be combined into
one law using half their even exponents; its squared absolute Fourier
transform is exactly the original product. This is not an approximation
and uses only product weights on independent tuples. -/
theorem encode_even_factors (p : ℕ → Law) (q : ℕ → ℕ) (m : ℕ) :
    ∃ v : Law, ∀ t : ℝ,
      ‖v.phi t‖^2 = ∏ i ∈ range m, ‖(p i).phi t‖^(2*q i) := by
  induction m with
  | zero =>
    exact ⟨Law.one,by intro t; simp [Law.phi_one]⟩
  | succ m ih =>
    obtain ⟨v,hv⟩ := ih
    refine ⟨v.combine ((p m).repeat (q m)),fun t => ?_⟩
    rw [Law.phi_combine,Law.phi_repeat,norm_mul,norm_pow,mul_pow,hv,prod_range_succ]
    rw [← pow_mul,Nat.mul_comm]

/-- Full rejection comparison with any finite number of remaining even
factors, as required by rolling backward through the merges. -/
theorem retained_product_integral {A : Type} [Fintype A] [DecidableEq A]
    (S : Finset A) (hp : 0 < S.card) (Z : ℕ) (hT : Fintype.card A = S.card+Z)
    (x : A → ℤ) (h : ℕ) (p : ℕ → Law) (q : ℕ → ℕ) (m : ℕ) :
    (∫ t in Set.Icc (0:ℝ) 1, ‖WeightedSinc.fourier (retainedWeight S) x t‖^(2*h) *
      (∏ i ∈ range m, ‖(p i).phi t‖^(2*q i))) ≤
      (1+(Z:ℝ)/S.card)^(2*h) *
      (∫ t in Set.Icc (0:ℝ) 1, ‖WeightedSinc.fourier (prefixWeight : A → ℝ) x t‖^(2*h) *
      (∏ i ∈ range m, ‖(p i).phi t‖^(2*q i))) := by
  obtain ⟨v,hv⟩ := encode_even_factors p q m
  simp_rw [← hv]
  simpa [Law.phi] using retained_integral S hp Z hT x h v.w v.x 1 v.nonneg

end
end MultiplicationBudget.RollingFourier
