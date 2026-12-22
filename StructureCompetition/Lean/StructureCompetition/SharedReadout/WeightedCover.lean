module

public import StructureCompetition.SharedReadout.LocalMass

/-!
# Testing fixed lists against continuous functions

All menu labels are counted, with repetitions. On a compact subinterval
of (0,π) there is no crossing of the angular cut at small tolerance.
The weighted estimate below is uniform over list sizes.
See SHARED-READOUT.md §2, especially lines 82–112.
-/

@[expose] public section
namespace StructureCompetition.SharedReadout
open Real Set Filter Topology
noncomputable section

def empirical {k : ℕ} (c : Fin k → ℝ) (ψ : ℝ → ℝ) : ℝ :=
  (∑ i, ψ (c i)) / k

lemma empirical_one {k : ℕ} (hk : 0 < k) (c : Fin k → ℝ) :
    empirical c (fun _ => 1) = 1 := by
  simp [empirical,hk.ne']

lemma empirical_sum {k : ℕ} (hk : 0 < k) (c : Fin k → ℝ) (ψ : ℝ → ℝ) (a r : ℝ) :
    (∑ i, 2 * (r * (ψ (c i) + a))) = 2 * ((k:ℝ)*r) * (empirical c ψ + a) := by
  rw [← Finset.mul_sum,← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,empirical]
  have hk' : (k:ℝ) ≠ 0 := by positivity
  field_simp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable (F : SharedFamily E) {ψ : ℝ → ℝ}

def score (n : ℕ) (ψ : ℝ → ℝ) (a : ℝ) :=
  mass (fun t => envelope F n t * ψ t) (π-a) - mass (fun t => envelope F n t * ψ t) a

theorem score_continuous (n : ℕ) (hψ : Continuous ψ) : Continuous (score F n ψ) := by
  have h : Continuous (fun t => envelope F n t * ψ t) := (envelope_continuous F n).mul hψ
  exact ((mass_continuous h).comp (continuous_const.sub continuous_id)).sub (mass_continuous h)

theorem select_score (hψ : Continuous ψ) {K b : ℝ}
    (hb : K*b < mass (fun t => density F t * ψ t) π) :
    ∃ n : ℕ, ∃ a : ℝ, 0 < a ∧ a ≤ π-a ∧ K*(b+a) < score F n ψ a := by
  obtain ⟨n,hn⟩ := ((envelope_mass_weighted F hψ).eventually (lt_mem_nhds hb)).exists
  have hp : K * (b+0) < score F n ψ 0 := by
    rw [score,mass_zero,sub_zero,sub_zero,add_zero]
    exact hn
  have hcon : Continuous (fun a => K * (b+a)) := continuous_const.mul
    (continuous_const.add continuous_id)
  have he := (hcon.continuousAt.eventually_lt (score_continuous F n hψ).continuousAt hp).and
    (eventually_lt_nhds pi_div_two_pos)
  have hu := he.filter_mono (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  have ha : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a := self_mem_nhdsWithin
  obtain ⟨a,⟨hh,hq⟩,ha'⟩ := (hu.and ha).exists
  exact ⟨n,a,ha',by linarith,hh⟩

theorem weighted_cover (n : ℕ) {a : ℝ} (ha : 0 < a) (ha' : a ≤ π-a)
    (hψ : Continuous ψ) (hn : ∀ t, 0 ≤ ψ t) :
    ∃ r : ℝ, 0 < r ∧ ∀ {k : ℕ}, 0 < k → ∀ (T : Fin k → Space E),
      (∀ i, T i ∈ grass F.A) → ∀ (c : Fin k → ℝ),
      (∀ i, closest F.frame (T i) (c i)) → worst F.W T < r →
      score F n ψ a ≤ 2 * ((k:ℝ) * worst F.W T) * (empirical c ψ + a) := by
  obtain ⟨r,hr,h⟩ := local_mass (envelope_continuous F n) (fun t => (envelope_pos F n t).le)
    hψ hn n F.pos ha ha
  refine ⟨r,hr,?_⟩
  intro k hk T hT c hc hw
  rw [← empirical_sum hk]
  have hcont : Continuous (fun t => envelope F n t * ψ t) := (envelope_continuous F n).mul hψ
  refine mass_cover_length ha' hcont c (fun i => worst F.W T * (ψ (c i) + a))
    (fun i => mul_nonneg (worst_nonneg _ _) (add_nonneg (hn _) ha.le)) ?_
  intro t ht
  obtain ⟨i,hi⟩ := chooseLoss_attained hk T (direction F.frame t)
  have hw' := hi.trans_le (chooseLoss_le_worst hk T
    (⟨_,(direction_mem F.frame t).2⟩ : F.W) (direction_unit F.frame t))
  refine ⟨i,h t ht (c i) (hc i).1 (sigma F (T i))
    ⟨sigma_lower F (hT i),sigma_le_one F _⟩ (worst F.W T)
    ⟨worst_nonneg _ _,hw⟩ ((singular_lower (hc i) t).trans hw') ?_⟩
  exact (envelope_le F n t (hT i)).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hw' (Nat.cast_nonneg _)) _)

end
end StructureCompetition.SharedReadout
