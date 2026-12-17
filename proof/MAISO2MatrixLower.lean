module

public import MAISO2Trees

@[expose] public section

/-! Every weighted prior admits a pure grid tree response whose expected
payoff is no more than terminal roundoff plus n times the coordinate
roundoff above that of the entire continuous adaptive strategy. We do not
choose a measurable argmin as a function of any private random tape. -/
open Set MeasureTheory Filter
open scoped BigOperators Classical ENNReal Topology
namespace MAIS.O2.Radius
noncomputable section
variable {G : Type} [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {K : G → Type} [∀ i, Fintype (K i)]

variable {Q : Type}
variable {T I U : Type} {ζ : ℝ}
variable [Fintype I] [Finite U] [Finite T] [Nonempty T]
    {p : I → U → ℝ} {L : T → I → ℝ} {v b : ℝ} {n : ℕ}

omit [Fintype G] in
theorem weighted_tree (hp : ∀ i q, p i q ∈ Icc (0:ℝ) 1)
    (hL : ∀ t i, L t i ∈ Icc (0:ℝ) 1) (hz : ζ ∈ Ico (0:ℝ) (1/2)) (hb : 0 ≤ b)
    (σ : I → Policy Q) (k : I → G) (x : ∀ i, Table (K (k i)))
    (hQ : ∀ q, ∃ u, ∀ i, |p i u-freqAt ζ (σ i) q| ≤ b)
    (hT : ∀ a : Report K, ∃ t, ∀ i, L t i ≤ cost (k i) (x i) a+v)
    {g : Payoff Q K} (hg : Plan Q K ζ n g) (a : I → ℝ) (ha : ∀ i, 0 ≤ a i) :
    ∃ t : Tree U T n, (∑ i, a i*game p L n t i) ≤ ∑ i, a i*(g (σ i) (k i) (x i)+(v+n*b)) := by
  induction hg generalizing a with
  | stop m μ =>
    letI := μ.property
    refine weighted_integral μ.val (game p L m) a (fun z i => cost (k i) (x i) z)
      (fun i => cost_int μ _ _) (v+m*b) ?_
    intro z
    obtain ⟨t,ht⟩ := hT z
    refine ⟨endAt t m,?_⟩
    rw [game_end]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      ((ht i).trans (by linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) hb])) (ha i)
  | @ask m q f g hf hg hl hr =>
    obtain ⟨u,hu⟩ := hQ q
    let e := fun i => freqAt ζ (σ i) q
    have he (i) : e i ∈ Icc (0:ℝ) 1 := freq_unit hz (σ i) q
    obtain ⟨s,hs⟩ := hl (fun i => a i*(1-e i))
      (fun i => mul_nonneg (ha i) (sub_nonneg.mpr (he i).2))
    obtain ⟨t,ht⟩ := hr (fun i => a i*e i) (fun i => mul_nonneg (ha i) (he i).1)
    refine ⟨fork u s t,?_⟩
    have hst := add_le_add hs ht
    rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib] at hst
    have hstep (i : I) :
        a i*game p L (m+1) (fork u s t) i ≤
          a i*(1-e i)*game p L m s i+a i*e i*game p L m t i+a i*b := by
      have h := toss_error (u:=game p L m s i) (v:=game p L m t i) (B:=0)
        (he i) (hu i) (game_bounds hp hL m s i) (game_bounds hp hL m t i)
        (by simp) (by simp)
      change a i*((1-p i u)*game p L m s i+p i u*game p L m t i) ≤ _
      linarith only [mul_le_mul_of_nonneg_left h (ha i)]
    apply le_trans (Finset.sum_le_sum fun i _ => hstep i)
    rw [Finset.sum_add_distrib]
    apply le_trans (add_le_add hst (le_refl _))
    rw [← Finset.sum_add_distrib]
    exact le_of_eq (Finset.sum_congr rfl fun i _ => by unfold e; push_cast; ring)
  | tape μ f _ hi ih =>
    exact weighted_integral μ (game p L _) a (fun w i => f w (σ i) (k i) (x i))
      (fun i => hi _ _ _) _ (fun w => ih w a ha)

#print axioms weighted_tree

omit [Fintype G] in
theorem game_lower [Nonempty I] [Nonempty G] {S : Law Q K}
    (hp : ∀ i q, p i q ∈ Icc (0:ℝ) 1)
    (hL : ∀ t i, L t i ∈ Icc (0:ℝ) 1) (hz : ζ ∈ Ico (0:ℝ) (1/2)) (hb : 0 ≤ b)
    (σ : I → Policy Q) (k : I → G) (x : ∀ i, Table (K (k i)))
    (hσ : ∀ i, (σ i,x i) ∈ S (k i))
    (hQ : ∀ q, ∃ u, ∀ i, |p i u-freqAt ζ (σ i) q| ≤ b)
    (hT : ∀ a : Report K, ∃ t, ∀ i, L t i ≤ cost (k i) (x i) a+v)
    (n : ℕ) : value (game p L n) - v - n*b ≤ R S ζ n := by
  refine le_csInf (ceil_nonempty S ζ n) ?_
  rintro t ⟨g,hg,h⟩
  have hrs (a : I → ℝ) (ha : a ∈ stdSimplex ℝ I) :=
    weighted_tree hp hL hz hb σ k x hQ hT hg a ha.1
  obtain ⟨d,hd,hd'⟩ := weighted_mix (game p L n)
    (fun i => g (σ i) (k i) (x i)+(v+n*b)) hrs
  have huv := (matrix_min (game p L n)).2
    (show t+(v+n*b) ∈ rowBounds (game p L n) from
      ⟨d,hd,fun i => (hd' i).trans (add_le_add (h _ _ _ (hσ i)) le_rfl)⟩)
  linarith

#print axioms game_lower

end
end MAIS.O2.Radius
