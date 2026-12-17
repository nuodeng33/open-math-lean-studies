module

public import ElevenNegativeMark
public import KBorderExclusion
public import NormalizeExtension
public import DyadicChamber

@[expose] public section

/-! The original IE-28 Theorem 1, with the actual Lagrange-integration
matrix, the uniform all-positive-diagonal quantifier, and relative
topology in every stage count at least twelve. -/
open Matrix Polynomial Filter Topology
open scoped BigOperators

namespace IE28
noncomputable section

def NormalizedObstruction (n : ℕ) : Prop :=
  ∃ c₀ : NormalizedChamber n,
    (∀ s : Set (Fin (n+1)), s.Nonempty → principalMinor (physicalK c₀.val) s ≠ 0) ∧
    ¬ PositiveUnity c₀.val

theorem normalize_eventual_obstruction {m : ℕ} (c : Fin m → ℝ)
    (hc : StrictMono c) (hp : ∀ i, 0 < c i)
    (hm : ∀ s : Set (Fin m), s.Nonempty → principalMinor (physicalK c) s ≠ 0)
    (h : ∀ᶠ t : ℝ in 𝓝[>] 0, ¬ PositiveUnity (distantNodes c t)) :
    NormalizedObstruction m := by
  have hPos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0<t := self_mem_nhdsWithin
  have hf : (𝓝[>] (0:ℝ)) ≤ 𝓝[≠] (0:ℝ) :=
    nhdsWithin_mono _ (fun _ hn => ne_of_gt hn)
  have hM := (K_distant_full_minors c hm).filter_mono hf
  obtain ⟨t,ht,htc,hmin,hno⟩ :=
    (hPos.and ((eventually_normalizing_distant c).and (hM.and h))).exists
  obtain ⟨c₀,hmc,hnc⟩ := K_normalized_append c t ht hc hp htc (fun s _ => hmin s)
    (fun p hp hs => hno ⟨p,hp,hs⟩)
  exact ⟨c₀,hmc,fun ⟨p,hp,hs⟩ => hnc p hp hs⟩

private theorem det_full_principal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (s : Set ι) (hs : s=Set.univ) : principalMinor A s = A.det := by
  classical
  let e : s ≃ ι := ⟨Subtype.val,(fun i => ⟨i,by rw [hs]; exact Set.mem_univ i⟩),
    (fun _ => Subtype.ext rfl),(fun _ => rfl)⟩
  unfold principalMinor
  exact Matrix.det_submatrix_equiv_self e A

theorem physical_cluster_with_negative_mark :
    ∃ c : Fin 11 → ℝ, StrictMono c ∧ (∀ i, 0 < c i) ∧
      (∀ s : Set (Fin 11), s.Nonempty → principalMinor (physicalK c) s ≠ 0) ∧
      ∃ d : Fin 11 → ℝ, (∀ i,0<d i) ∧ oneSpectrum (diagonal d*physicalK c) ∧
        (∑ i, (((diagonal d*physicalK c-1)^(Fintype.card (Fin 11)-1))*ᵥd) i) < 0 ∧
        ∀ w : Fin 11 → ℝ, (∀ i,0<w i) →
          oneSpectrum (diagonal w*physicalK c) → w = d := by
  obtain ⟨C⟩ := separated_ordinary_eleven
  have hd : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  have hf : (𝓝[>] (0:ℝ)) ≤ 𝓝[≠] (0:ℝ) :=
    nhdsWithin_mono _ (fun _ hn => ne_of_gt hn)
  have hp := (compressedNodes_positive C.x).filter_mono (nhdsWithin_le_nhds :
    (𝓝[>] (0:ℝ)) ≤ 𝓝 (0:ℝ))
  have hm := (compressedK_proper_minors C.x C.minors).filter_mono hf
  obtain ⟨δ,hδ,hp,hm,hD⟩ := (hd.and (hp.and (hm.and (eleven_physical_negative_mark C)))).exists
  let c := compressedNodes C.x δ
  have hc : StrictMono c := by
    intro i j hij
    change 1+δ*C.x i < 1+δ*C.x j
    simpa only [add_comm] using add_lt_add_left (mul_lt_mul_of_pos_left (C.increasing hij) hδ) 1
  obtain ⟨d,hd,hds,hn,hu⟩ := hD
  refine ⟨c,hc,hp,?_,d,hd,?_,?_,?_⟩
  · intro s hs
    by_cases H : s = Set.univ
    · rw [det_full_principal _ s H,physicalK_det c hc.injective (fun i => (hp i).ne')]
      exact ne_of_gt (div_pos (by positivity) (Finset.prod_pos (fun i _ => hp i)))
    · exact hm s hs H
  · simpa [oneSpectrum] using hds
  · simpa [physicalShifted,Fintype.card_fin] using hn
  · intro w hw hsw
    exact hu w hw (by simpa [oneSpectrum] using hsw)

theorem twelve_node_obstruction : NormalizedObstruction 11 := by
  obtain ⟨c,hc,hp,hm,d,hd,hS,hN,hU⟩ := physical_cluster_with_negative_mark
  exact normalize_eventual_obstruction c hc hp hm
    (distant_obstruction_of_negative_mark c d hm (by decide) hS hU hN)

theorem normalized_obstruction_succ {n : ℕ} (h : NormalizedObstruction n) :
    NormalizedObstruction (n+1) := by
  obtain ⟨c,hm,hno⟩ := h
  exact normalize_eventual_obstruction c.val c.property.1 c.property.2.1 hm
    (distant_obstruction_of_obstruction c.val hm hno)

theorem normalized_obstruction_all {n : ℕ} (h : 11 ≤ n) : NormalizedObstruction n := by
  induction n, h using Nat.le_induction with
  | base => exact twelve_node_obstruction
  | succ n _ ih => exact normalized_obstruction_succ ih

/-- For every stage count n+1≥12 there is a nonempty relatively open
family and a dyadic member with a positive uniform lower bound on the
spectral radius for every positive real diagonal preconditioner. -/
theorem theorem_one {n : ℕ} (h : 12 ≤ n+1) :
    ∃ O : Set (NormalizedChamber n), IsOpen O ∧ O.Nonempty ∧
      (∃ c ∈ O, ∃ m : ℕ, ∀ i, ∃ a : ℤ, c.val i = (a : ℝ) / (2:ℝ)^m) ∧
      ∃ ε > 0, ∀ c ∈ O, ∀ d : Fin (n+1) → ℝ, (∀ i, 0 < d i) →
        ε ≤ rootRadius ((1 : Matrix _ _ ℂ) - cm ((diagonal d)⁻¹ * collocationQ c.val)) := by
  obtain ⟨c,hm,hno⟩ := normalized_obstruction_all (n := n) (by omega)
  have h' (d : Fin (n+1) → ℝ) (hd : ∀ i,0<d i) :
      ¬ RepeatedOne (diagonal d*physicalK c.val) := by
    intro H
    exact hno ⟨d,hd,H.trans oneSpectrum_one⟩
  obtain ⟨O,ho,hOc,hD,hG⟩ := normalized_chamber_stiff_gap_dyadic c hm h'
  exact ⟨O,ho,⟨c,hOc⟩,hD,hG⟩

#print axioms IE28.twelve_node_obstruction
#print axioms IE28.theorem_one

end
end IE28
