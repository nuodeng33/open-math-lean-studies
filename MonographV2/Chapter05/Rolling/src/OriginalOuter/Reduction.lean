module

public import OriginalOuter.Mixtures

@[expose] public section
namespace MultiplicationBudget.OriginalOuter
open Finset MeasureTheory ActivationBudget ActivationPartition WideWeightedActivation
noncomputable section

def sharedProduct (g : ℕ) (G : ℕ → Finset ℕ) (h : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∏ i ∈ range g, ‖FourierSharing.mixed (mu (G i) t) (mu (G (g-1)) t)‖^(h i)

/-- Actual mixed-source product of independent q0 uniform samples and q1
lambda samples. The exact weighted atom law is retained for the outer bound. -/
def outerAtom (g : ℕ) (G : ℕ → Finset ℕ) (L : ℕ → ℝ) (K : ℝ) (a : ℤ) : ℝ :=
  let P := sourceUnion g G
  let p := q0 P.card K
  let q := q1 g G L K
  atom (prodWeight
    (WeightedSinc.sampleWeight (fun z : P => muWeight P z) p)
    (WeightedSinc.sampleWeight (fun z : P => lambdaWeight g G L z) q))
    (fun z : (Fin p → P) × (Fin q → P) =>
      DiscreteFourier.samples (fun v : P => ((v:ℕ):ℤ)) p z.1 +
      DiscreteFourier.samples (fun v : P => ((v:ℕ):ℤ)) q z.2) a

lemma normalizer_ge_card (g : ℕ) (G : ℕ → Finset ℕ) (L : ℕ → ℝ)
    (hd : (↑(range g) : Set ℕ).PairwiseDisjoint G)
    (hL : ∀ i ∈ range g, 2 ≤ L i) :
    ((sourceUnion g G).card:ℝ) ≤ normalizer g G L := by
  have he : ((sourceUnion g G).card:ℝ) = ∑ i ∈ range g, ((G i).card:ℝ) := by
    exact_mod_cast source_count g G hd
  rw [he]
  unfold normalizer
  exact sum_le_sum fun i hi => by
    simpa using mul_le_mul_of_nonneg_left (logTwo_ge_one (hL i hi)) (Nat.cast_nonneg ((G i).card))

theorem original_pointwise (g : ℕ) (G : ℕ → Finset ℕ) (L h : ℕ → ℝ) (K : ℝ) (t : ℝ)
    (hd : (↑(range g) : Set ℕ).PairwiseDisjoint G)
    (hG : ∀ i ∈ range g, (G i).Nonempty)
    (hK : 0 < K) (hP : K ≤ ((sourceUnion g G).card:ℝ))
    (hL : ∀ i ∈ range g, 2 ≤ L i)
    (hs : ∀ i ∈ range g, ((G i).card:ℝ) ≤ 2*L i*K)
    (hh : ∀ i ∈ range g, (2:ℝ)^71*L i*logTwo (L i) ≤ h i) :
    sharedProduct g G h t ≤
      ‖mu (sourceUnion g G) t‖^(2*q0 (sourceUnion g G).card K) *
      ‖phi (sourceUnion g G) (lambdaWeight g G L) t‖^(2*q1 g G L K) +
        2*Real.exp (-(q0 (sourceUnion g G).card K:ℝ)) := by
  let P := sourceUnion g G
  have hp : 0 < (P.card:ℝ) := hK.trans_le hP
  have hPB := normalizer_ge_card g G L hd hL
  have hN : 0 < normalizer g G L := hp.trans_le hPB
  have ha : ∀ i ∈ range g, 0 ≤ alpha0 g G i := fun i _ => by unfold alpha0; positivity
  have hb : ∀ i ∈ range g, 0 ≤ alpha1 g G L i := fun i hi =>
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith [logTwo_ge_one (hL i hi)])) hN.le
  have fit : ∀ i ∈ range g, 16*(q0 P.card K:ℝ)*alpha0 g G i +
      16*(q1 g G L K:ℝ)*alpha1 g G L i ≤ h i := by
    intro i hi
    exact exponent_fit P.card (normalizer g G L) K (G i).card (L i) (h i)
      hK hP hPB (Nat.cast_nonneg _) (hs i hi) (hL i hi) (hh i hi)
  have hq : q0 P.card K ≤ q1 g G L K := q0_le_q1 hK hPB
  have h := two_shared (range g) (alpha0 g G) (alpha1 g G L) h (fun i => mu (G i) t)
    (mu (G (g-1)) t) (q0 P.card K) (q1 g G L K) ha (alpha0_sum g G hd hp)
    hb (alpha1_sum g G L hN) (fun i _ => mu_norm_bound (G i) t) (mu_norm_bound _ _) hq fit
  rw [source_mu g G t hd hG,lambda_repr g G L t hG] at h
  exact h

lemma muWeight_total {P : Finset ℕ} (hp : 0 < (P.card:ℝ)) :
    ∑ z ∈ P, muWeight P z = 1 := by
  unfold muWeight
  rw [sum_const,nsmul_eq_mul]
  field_simp

theorem integral_product_le_atom (g : ℕ) (G : ℕ → Finset ℕ) (L h : ℕ → ℝ) (K b : ℝ)
    (hd : (↑(range g) : Set ℕ).PairwiseDisjoint G)
    (hG : ∀ i ∈ range g, (G i).Nonempty)
    (hK : 0 < K) (hP : K ≤ ((sourceUnion g G).card:ℝ))
    (hL : ∀ i ∈ range g, 2 ≤ L i)
    (hs : ∀ i ∈ range g, ((G i).card:ℝ) ≤ 2*L i*K)
    (hh : ∀ i ∈ range g, (2:ℝ)^71*L i*logTwo (L i) ≤ h i)
    (cap : ∀ a, outerAtom g G L K a ≤ b) :
    (∫ t in Set.Icc (0:ℝ) 1, sharedProduct g G h t) ≤
      b + 2*Real.exp (-(q0 (sourceUnion g G).card K:ℝ)) := by
  let P := sourceUnion g G
  let p := q0 P.card K
  let q := q1 g G L K
  let u : P → ℝ := fun z => muWeight P z
  let v : P → ℝ := fun z => lambdaWeight g G L z
  let x : P → ℤ := fun z => (z:ℕ)
  let W := prodWeight (WeightedSinc.sampleWeight u p) (WeightedSinc.sampleWeight v q)
  let X : (Fin p → P) × (Fin q → P) → ℤ := fun z =>
    DiscreteFourier.samples x p z.1 + DiscreteFourier.samples x q z.2
  have hp : 0 < (P.card:ℝ) := hK.trans_le hP
  have hN := normalizer_positive g G L hd hp hL
  have hu : ∀ i : P, 0 ≤ u i := fun i => by dsimp [u,muWeight]; positivity
  have hv : ∀ i : P, 0 ≤ v i := fun i => lambda_nonneg g G L hN hL i
  have wu : ∑ i : P, u i = 1 := (sum_coe_sort P (muWeight P)).trans (muWeight_total hp)
  have wv : ∑ i : P, v i = 1 := (sum_coe_sort P (lambdaWeight g G L)).trans (lambda_sum g G L hN)
  have hW : ∀ i, 0 ≤ W i := fun i => mul_nonneg
    (WeightedSinc.sampleWeight_nonneg u p hu i.1) (WeightedSinc.sampleWeight_nonneg v q hv i.2)
  have hW1 : ∑ i, W i = 1 := prodWeight_total _ _
    (WeightedSinc.sampleWeight_total u p wu) (WeightedSinc.sampleWeight_total v q wv)
  have hX : ∀ s, atom W X s ≤ b := cap
  have hform (t : ℝ) : WeightedSinc.fourier W X t =
      mu P t^p * phi P (lambdaWeight g G L) t^q := by
    unfold W X
    rw [weighted_fourier_add,WeightedSinc.fourier_samples,WeightedSinc.fourier_samples]
    change WeightedSinc.fourier (fun z : P => muWeight P z) (fun z : P => ((z:ℕ):ℤ)) t^p * _ = _
    rw [WeightedSinc.points_fourier,WeightedSinc.points_fourier]
    rfl
  have ha := weighted_parseval_bound W X b hW hW1 hX
  simp_rw [hform,norm_mul,norm_pow,mul_pow,← pow_mul] at ha
  rw [mul_comm p 2,mul_comm q 2] at ha
  let D := Set.Icc (0:ℝ) 1
  have cμ (S : Finset ℕ) : Continuous (mu S) := continuous_phi S (muWeight S)
  have cLam := continuous_phi P (lambdaWeight g G L)
  have hn : ∀ i ∈ range g, 0 ≤ h i := fun i hi =>
    (mul_nonneg (mul_nonneg (by positivity) (by linarith [hL i hi])) (by linarith [logTwo_ge_one (hL i hi)])).trans (hh i hi)
  have cprod : Continuous (sharedProduct g G h) := by
    unfold sharedProduct
    apply continuous_finsetProd
    intro i hi
    have c : Continuous (fun t => ‖FourierSharing.mixed (mu (G i) t) (mu (G (g-1)) t)‖) := by
      unfold FourierSharing.mixed
      exact (((cμ (G i)).add (cμ (G (g-1)))).div_const _).norm
    exact c.rpow_const (fun _ => Or.inr (hn i hi))
  have hR : Continuous (fun t => ‖mu P t‖^(2*p)*‖phi P (lambdaWeight g G L) t‖^(2*q) +
      2*Real.exp (-(p:ℝ))) :=
    (((cμ P).norm.pow _).mul (cLam.norm.pow _)).add continuous_const
  have hmono := setIntegral_mono (μ:=volume) (s:=Set.Icc (0:ℝ) 1) cprod.integrableOn_Icc hR.integrableOn_Icc
    (fun t => original_pointwise g G L h K t hd hG hK hP hL hs hh)
  have hi₁ : IntegrableOn (fun t : ℝ => ‖mu P t‖^(2*p)*‖phi P (lambdaWeight g G L) t‖^(2*q)) D :=
    (((cμ P).norm.pow _).mul (cLam.norm.pow _)).integrableOn_Icc
  have hi₂ : IntegrableOn (fun _ : ℝ => 2*Real.exp (-(p:ℝ))) D := continuous_const.integrableOn_Icc
  rw [integral_add hi₁ hi₂,setIntegral_const,Real.volume_real_Icc] at hmono
  norm_num at hmono
  exact hmono.trans (add_le_add ha le_rfl)

end
end MultiplicationBudget.OriginalOuter
