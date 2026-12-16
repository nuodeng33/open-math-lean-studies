import ParitySingleGates

/-! No nonperiodic linearization assumptions: the actual radial identity
rules out simultaneous strictly positive mask exponents. -/
noncomputable section
namespace MAIS.CoinLine.Parity.SingleTail
open Finset Filter Real Mixed MeasureTheory
open scoped Topology
attribute [local irreducible] live

def gradient (S : State) (M : Finset Site) : Hidden :=
  (∑ i ∈ M, flow S i, ∑ i ∈ M, flow S i * (p i:ℝ), ∑ i ∈ M, flow S i * (c i:ℝ))
def gradient0 (M : Finset Site) : Hidden :=
  (∑ i ∈ M, weight eps i/2*label i,
   ∑ i ∈ M, weight eps i/2*label i*(p i:ℝ), ∑ i ∈ M, weight eps i/2*label i*(c i:ℝ))

theorem gradient_limit {Y : ℕ → State} {U : Hidden}
    (ha : Tendsto (fun n => a (Y n)) atTop (𝓝 0))
    (hu : Tendsto (fun n => u (Y n)) atTop (𝓝 U)) (M : Finset Site) :
    Tendsto (fun n => gradient (Y n) M) atTop (𝓝 (gradient0 M)) := by
  refine (tendsto_finset_sum _ (fun i _ => (residual_limit ha hu i).mul_const _)).prodMk_nhds ?_
  refine (tendsto_finset_sum _ (fun i _ => ((residual_limit ha hu i).mul_const _).mul_const _)).prodMk_nhds ?_
  exact tendsto_finset_sum _ (fun i _ => ((residual_limit ha hu i).mul_const _).mul_const _)

def exponent (η : ℝ) (U : Hidden) (M : Finset Site) : ℝ :=
  η^2 * size (gradient0 M) + 2 * limitQ η U - 4
def exponentAt (η : ℝ) (U : Hidden) (S : State) (M : Finset Site) : ℝ :=
  η^2 * size (gradient S M) + 2 * crossQ η U S - 4

theorem exponent_limit {Y : ℕ → State} {U : Hidden} (η : ℝ)
    (ha : Tendsto (fun n => a (Y n)) atTop (𝓝 0))
    (hu : Tendsto (fun n => u (Y n)) atTop (𝓝 U)) (M : Finset Site) :
    Tendsto (fun n => exponentAt η U (Y n) M) atTop (𝓝 (exponent η U M)) := by
  have hs : Continuous size := by unfold size;fun_prop
  exact (((hs.tendsto _).comp (gradient_limit ha hu M)).const_mul _ |>.add
    ((cross_limit η ha hu).const_mul _)).sub_const _

theorem hidden_sq (η : ℝ) (S : State) {M : Finset Site} (hM : live L (u S) = M) :
    size (u (update L eps η S)-u S) = η^2 * size (gradient S M) * (a S)^2 := by
  simp only [gradient,size,Prod.fst_sub,Prod.snd_sub]
  change ((u S).1+η*a S*(∑ i ∈ live L (u S),flow S i)-(u S).1)^2 +
    ((u S).2.1+η*a S*(∑ i ∈ live L (u S),flow S i*(p i:ℝ))-(u S).2.1)^2 +
    ((u S).2.2+η*a S*(∑ i ∈ live L (u S),flow S i*(c i:ℝ))-(u S).2.2)^2 = _
  rw [hM];ring

private theorem positive_radius_impossible {E : ℕ → ℝ} (hlim : Tendsto E atTop (𝓝 0))
    (hinc : ∀ᶠ n in atTop, E n < E (n+1))
    (hn : ∀ n, 0 < E n) : False := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hinc
  have hb (n : ℕ) (h : N ≤ n) : E N ≤ E n := by
    induction n,h using Nat.le_induction with
    | base => exact le_rfl
    | succ n h ih => exact ih.trans (hN n h).le
  have hl := hlim.eventually (gt_mem_nhds (show (0:ℝ) < E N from hn N))
  obtain ⟨n,h1,h2⟩ := ((eventually_ge_atTop N).and hl).exists
  exact h2.not_ge (hb n h1)

/-- Exact reduction for arbitrary finite late mask alphabet, with no
fixed mask, no bounded-run assumption, and no ratios divided by readout. -/
theorem one_nonpositive_exponent {Y : ℕ → State} {η : ℝ} {U : Hidden}
    (hy : motion η Y) (ha0 : ∀ n, a (Y n) ≠ 0)
    (ha : Tendsto (fun n => a (Y n)) atTop (𝓝 0))
    (hu : Tendsto (fun n => u (Y n)) atTop (𝓝 U)) (hb : balanced U)
    (S : Finset (Finset Site)) (hS : ∀ᶠ n in atTop, live L (u (Y n)) ∈ S) :
    ∃ M ∈ S, exponent η U M ≤ 0 := by
  classical
  by_contra! h
  have hnear : ∀ᶠ n in atTop, Near U (u (Y n)) := hu.eventually (near_nhds U)
  have hpos : ∀ᶠ n in atTop, ∀ M ∈ S, 0 < exponentAt η U (Y n) M := by
    apply (eventually_all_finset (I:=S)).mpr
    intro M hM
    exact (exponent_limit η ha hu M).eventually (lt_mem_nhds (h M hM))
  have hinc : ∀ᶠ n in atTop, distSq U (Y n) < distSq U (Y (n+1)) := by
    filter_upwards [hS,hnear,hpos] with n hM hN hP
    have he := energy_exact η hb (S:=Y n) hN
    rw [hidden_sq η (Y n) rfl] at he
    have hp := mul_pos (hP _ hM) (sq_pos_of_ne_zero (ha0 n))
    rw [hy n]
    unfold exponentAt at hp
    nlinarith only [he,hp,sq_nonneg (a (Y n)+a (update L eps η (Y n)))]
  have hl : Tendsto (fun n => distSq U (Y n)) atTop (𝓝 0) := by
    let K : Hidden → ℝ := size
    have hK : Continuous K := by unfold K size;fun_prop
    have ht := (((hK.tendsto (U-U)).comp (hu.sub_const U)).add (ha.pow 2))
    simpa [distSq,K,size] using ht
  exact positive_radius_impossible hl hinc (fun n => by
    unfold distSq size
    exact add_pos_of_nonneg_of_pos (by positivity) (sq_pos_of_ne_zero (ha0 n)))

theorem single_exponent {η : ℝ} {S : State} {U : Hidden} (hv : VisibleEnd η S U)
    {t : Site} (ht : g U t = 0) (huniq : ∀ j, j ≠ t → g U j ≠ 0) :
    exponent η U (live L U) ≤ 0 ∨ exponent η U (insert t (live L U)) ≤ 0 := by
  classical
  obtain ⟨hy,ha0,_,ha,hu⟩ := hv.1
  have hS : ∀ᶠ n in atTop, live L (u (Z η n S)) ∈ ({live L U, insert t (live L U)} :
      Finset (Finset Site)) := by
    filter_upwards [unique_tie_two_masks hu ht huniq] with n hn
    simpa only [mem_insert,mem_singleton] using hn
  obtain ⟨M,hM,h⟩ := one_nonpositive_exponent hy ha0 ha hu hv.2.2.1 _ hS
  simp only [mem_insert,mem_singleton] at hM
  rcases hM with rfl|rfl
  · exact Or.inl h
  · exact Or.inr h

#print axioms one_nonpositive_exponent
#print axioms single_exponent
end MAIS.CoinLine.Parity.SingleTail
