import MAISDecayCharacters
import MAISDecaySpectral

/-! Exact character support of all maximizing directions, not just one ray. -/
namespace MAIS.Decay
noncomputable section
open Set Filter Topology

variable {G : Type} [Group G] [Fintype G] {ι : Type*} [Fintype ι]
  {χ : G → ℝ} {x : Weights ι G}

/-- At equality each row is its value at the correct output, multiplied
by the sign character pulled back under c ↦ a b c⁻¹. -/
def Aligned (χ : G → ℝ) (x : Weights ι G) := ∀ a b c,
  networkLogits x.1 x.2.1 x.2.2 a b c =
    networkLogits x.1 x.2.1 x.2.2 a b (a*b) * χ (a*b*c⁻¹)

theorem IsSign.aligned (s : IsSign χ) (h : ∃! H : Subgroup G, H.index = 2)
    (hx : sizeSq x = 1) (he : corr x = decayThreshold G) : Aligned χ x := by
  have hh := decayThreshold_eq_universal_iff_index_two (G:=G) |>.mpr h.exists
  have hm : corr x = universalBound G * sizeSq x := by rw [hx,he,hh,mul_one]
  have hy := (network_sharp_iff _ _ _).mp hm
  intro a b c
  unfold networkLogits
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases hy i with hz | ⟨k,ε,η,φ,_,_,_,hf,hg,hn,_,_,hw⟩
  · simp [hz.2.2]
  · have heq : φ = χ := s.eq_of_unique_kernel ⟨hf,hg,hn⟩ h
    subst φ
    rw [hw,hw,s.mul (a*b), s.inv_val]
    rcases s.sign (a*b) with h1|h1 <;> rw [h1] <;> ring

private def shuffle (a b : G) := (Equiv.inv G).trans (Equiv.mulLeft (a*b))

theorem Aligned.centered_eq (ha : Aligned χ x) (s : IsSign χ) (a b c : G) :
    centered x a b c = networkLogits x.1 x.2.1 x.2.2 a b c := by
  have he : (∑ d, χ (a*b*d⁻¹)) = 0 := ((shuffle a b).sum_comp χ).trans s.sum_zero
  have hn : (∑ d, networkLogits x.1 x.2.1 x.2.2 a b d) = 0 := calc
    _ = ∑ d, networkLogits x.1 x.2.1 x.2.2 a b (a*b) * χ (a*b*d⁻¹) :=
      Finset.sum_congr rfl fun d _ => ha a b d
    _ = 0 := by rw [← Finset.mul_sum,he,mul_zero]
  simp [centered,center,mean,hn]

open private MAIS.Decay.tableMean_mono MAIS.Decay.tableMean_const from MAISDecayObjective

theorem Aligned.tensor_bound (ha : Aligned χ x) (s : IsSign χ) (hx : sizeSq x = 1) :
    Real.sqrt 2 * tensorNorm x ≤ 1 := by
  have hh (a b c : G) : centered x a b c ^ 2 ≤ 1/2 := by
    rw [ha.centered_eq s]
    have hu := logit_radius x a b c
    rw [hx] at hu
    have H := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)) hu 2
    rw [mul_pow,Real.sq_sqrt (by norm_num),sq_abs] at H
    linarith
  have hk (a b : G) : mean (fun c => centered x a b c ^ 2) ≤ 1/2 := by
    unfold mean
    rw [div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
    exact (Finset.sum_le_sum (s:=Finset.univ) (fun c _ => hh a b c)).trans_eq
      (by simp [mul_comm])
  have hA := MAIS.Decay.tableMean_mono hk
  rw [MAIS.Decay.tableMean_const] at hA
  unfold tensorNorm
  rw [← Real.sqrt_mul (by norm_num)]
  exact Real.sqrt_le_one.mpr (by linarith)

theorem tensor_pos_of_corr (hc : 0 < corr x) : 0 < tensorNorm x := by
  have hg : 0 < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  unfold tensorNorm tableMean mean
  rw [Real.sqrt_pos]
  apply div_pos _ (by positivity)
  by_contra! hu
  have hnn (a b : G) : 0 ≤ (∑ c, centered x a b c ^ 2) / Fintype.card G :=
    div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) hg.le
  have hz (a b c : G) : centered x a b c = 0 := by
    have he : (∑ d, centered x a b d ^ 2) / Fintype.card G ≤ 0 :=
      le_trans (Finset.single_le_sum (f:=fun b => (∑ d, centered x a b d ^ 2) / Fintype.card G)
        (fun j _ => hnn a j) (Finset.mem_univ b)) ((Finset.single_le_sum
          (f:=fun a => ∑ b, (∑ d, centered x a b d ^ 2) / Fintype.card G)
          (fun i _ => Finset.sum_nonneg (fun j _ => hnn i j)) (Finset.mem_univ a)).trans hu)
    rw [div_le_iff₀ hg,zero_mul] at he
    have hi := (Finset.single_le_sum (f:=fun d => centered x a b d ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ c)).trans he
    exact sq_eq_zero_iff.mp (le_antisymm hi (sq_nonneg _))
  unfold corr at hc
  rw [network_correlation_eq_centered_logits] at hc
  unfold centered at hz
  simp [hz] at hc

theorem Aligned.beta (ha : Aligned χ x) (s : IsSign χ) (φ : G → ℂ) :
    characterBeta x φ =
      ((corr x : ℂ) * (Fintype.card G : ℂ)^2 * (∑ d, signC χ d * star (φ d))) /
      ((Fintype.card G : ℂ)^3 * tensorNorm x) := by
  have ht (a b : G) :
      (∑ c, (centered x a b c : ℂ) * star (φ (a*b*c⁻¹))) =
        (centered x a b (a*b) : ℂ) * (∑ d, signC χ d * star (φ d)) := by
    rw [← (shuffle a b).sum_comp (fun d => signC χ d * star (φ d)),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    rw [ha.centered_eq s,ha.centered_eq s,ha a b c,Complex.ofReal_mul,mul_assoc]
    rfl
  have hm : (corr x : ℂ) * (Fintype.card G : ℂ)^2 =
      ∑ a, ∑ b, (centered x a b (a*b) : ℂ) := by
    unfold corr centered
    rw [network_correlation_eq_centered_logits]
    push_cast
    exact div_mul_cancel₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
  unfold characterBeta
  simp only [ht,← Finset.sum_mul,hm]

theorem Aligned.sign_weight (ha : Aligned χ x) (s : IsSign χ) (hx : sizeSq x = 1)
    (hc : 0 < corr x) : Real.sqrt 2 * corr x ≤ classWeight x {signC χ} := by
  have hχ : (∑ d, signC χ d * star (signC χ d)) = (Fintype.card G : ℂ) := by
    rw [Finset.sum_congr (g:=fun _ => (1:ℂ)) rfl fun d _ => by
      rcases s.sign d with hh|hh <;> simp [signC,hh]]
    simp
  have hp := tensor_pos_of_corr hc
  have he : characterBeta x (signC χ) = ((corr x / tensorNorm x : ℝ) : ℂ) := by
    rw [ha.beta s,hχ,Complex.ofReal_div]
    have hg : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have ht : (tensorNorm x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
    field_simp
  unfold classWeight
  rw [Finset.sum_singleton,he, Real.sqrt_sq (norm_nonneg _),Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (div_pos hc hp),le_div_iff₀ hp]
  linarith only [mul_le_mul_of_nonneg_right (ha.tensor_bound s hx) hc.le]

theorem Aligned.other_weight (ha : Aligned χ x) (s : IsSign χ) {C : Finset (G → ℂ)}
    (hC : C ∈ characterClasses G) (hn : C ≠ {signC χ}) : classWeight x C = 0 := by
  classical
  obtain ⟨φ,⟨hφ,_⟩,rfl⟩ := hC
  have he : φ ≠ signC χ := by
    intro he
    subst φ
    have hs : star (signC χ) = signC χ := by ext; simp [signC]
    exact hn (by simp [conjugateClass,hs])
  have ho := s.orth hφ he
  have ho' : (∑ d, signC χ d * star (φ d)) = 0 := by
    have hh := congrArg star ho
    rw [star_sum,star_zero] at hh
    simpa [signC,star_mul,mul_comm] using hh
  have h0 : characterBeta x φ = 0 := by rw [ha.beta s,ho',mul_zero,zero_div]
  have h1 : characterBeta x (star φ) = 0 := by simp [ha.beta s,ho]
  unfold classWeight
  rw [Finset.sum_eq_zero (fun ψ hψ => by
    simp only [conjugateClass,Finset.mem_insert,Finset.mem_singleton] at hψ
    rcases hψ with rfl|rfl <;> simp [h0,h1])]
  exact Real.sqrt_zero

theorem IsSign.sharp_spectrum [Nontrivial G]
    (s : IsSign χ) (h : ∃! H : Subgroup G, H.index = 2)
    {ε : ℝ} (hp : 0 < ε) (he : ε < Real.sqrt 2 * decayThreshold G)
    (hx : sizeSq x = 1) (hc : corr x = decayThreshold G) :
    ∀ᶠ z in 𝓝 x, keySet (characterClasses G) ε z = {{signC χ}} := by
  have ha := s.aligned h hx hc
  have hpos : 0 < corr x := hc.symm ▸ decayThreshold_pos
  refine keySet_singleton_near (tensor_pos_of_corr hpos) (finite_characterClasses G)
    s.sign_class ?_ (fun D hd hn => (ha.other_weight s hd hn).trans_lt hp)
  rw [← hc] at he
  exact he.trans_le (ha.sign_weight s hx hpos)

theorem IsSign.sign_chamber [Nontrivial G] [Nonempty ι]
    (s : IsSign χ) (h : ∃! H : Subgroup G, H.index = 2)
    {ε : ℝ} (hp : 0 < ε) (he : ε < Real.sqrt 2 * decayThreshold G) :
    ∃ U : Set (Weights ι G), IsOpen U ∧ U.Nonempty ∧ Disjoint U (inactive ι G) ∧
      (∀ z ∈ U, keySet (characterClasses G) ε z = {{signC χ}}) ∧
      ∀ r ≥ decayThreshold G, ∀ x v, IsClarkeFlow r x v → x 0 ∈ U →
        ∀ t : ℝ, 0 ≤ t → keySet (characterClasses G) ε (x t) = {{signC χ}} := by
  apply near_sharp_chamber
  · exact fun _ h1 h2 => s.sharp_spectrum h hp he h1 h2
  · intro z k hk hz
    rw [keySet_scale z hk] at hz
    exact hz

#print axioms IsSign.sign_chamber
#print axioms IsSign.aligned
#print axioms Aligned.sign_weight
#print axioms Aligned.other_weight
end
end MAIS.Decay
