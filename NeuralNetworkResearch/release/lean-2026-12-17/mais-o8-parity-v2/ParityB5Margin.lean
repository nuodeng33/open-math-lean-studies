import ParityB5Original
import ParityB5Stable

/-! The common-box compactness claim in B.5 at the actual B.1 maps.
We record uniform graph errors after normalization and one-sided
weak-cut errors. Shape changes that have no such control are not
asserted to be small perturbations. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart.B5
open MeasureTheory Set Real Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace Classical
open MAIS.CoinLine MAIS.CoinLine.Mixed MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original
open MAIS.CoinLine.ParityChart MAIS.CoinLine.Parity.History
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

variable {b : OrthonormalBasis (Fin 3) ℝ E3} {η ζ₀ δ : ℝ} {K : Set Plane} {n : ℕ}

/-- Extend a signed half-map continuously by clamping the positive
denominator. Only the region on which it is unchanged is ever counted. -/
def safeHalf (δ η : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3) (m : Choice) (σ : ℝ)
    (p : ℝ × Plane) : Plane :=
  (max δ (radius η p.1 b m σ p.2))⁻¹ • (p.2 + σ • fixedGradient b m)

def secondDen (δ η : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3) (m : OpenMasks b)
    (p : ℝ × Plane) : ℝ :=
  radius η p.1 b Length827Bridge.full (-1) (safeHalf δ η b (openChoice m) 1 p)

def safePair (δ η : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3) (m : OpenMasks b)
    (p : ℝ × Plane) : Plane :=
  safeHalf δ η b Length827Bridge.full (-1) (p.1, safeHalf δ η b (openChoice m) 1 p)

def badness (b : OrthonormalBasis (Fin 3) ℝ E3) (m : OpenMasks b) (i : Site)
    (x : Plane) : ℝ :=
  if i ∈ pattern (openChoice m) then -g (planeH b x) i else g (planeH b x) i

theorem radius_cont (η : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3) (m : Choice) (σ : ℝ) :
    Continuous (fun p : ℝ × Plane => radius η p.1 b m σ p.2) := by
  unfold radius readout planeE
  fun_prop

theorem safeHalf_cont (hδ : 0 < δ) (η : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3)
    (m : Choice) (σ : ℝ) : Continuous (safeHalf δ η b m σ) := by
  unfold safeHalf
  exact ((continuous_const.max (radius_cont η b m σ)).inv₀
    (fun _ => (hδ.trans_le (le_max_left ..)).ne')).smul (continuous_snd.add continuous_const)

theorem secondDen_cont (hδ : 0 < δ) (η : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3)
    (m : OpenMasks b) : Continuous (secondDen δ η b m) :=
  (radius_cont η b Length827Bridge.full (-1)).comp
    (continuous_fst.prodMk (safeHalf_cont hδ η b (openChoice m) 1))

theorem safePair_cont (hδ : 0 < δ) (η : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3)
    (m : OpenMasks b) : Continuous (safePair δ η b m) :=
  (safeHalf_cont hδ η b Length827Bridge.full (-1)).comp
    (continuous_fst.prodMk (safeHalf_cont hδ η b (openChoice m) 1))

theorem badness_cont (b : OrthonormalBasis (Fin 3) ℝ E3) (m : OpenMasks b) (i : Site) :
    Continuous (badness b m i) := by
  unfold badness
  split
  · exact (plane_gate_cont b i).neg
  · exact plane_gate_cont b i

theorem safeHalf_eq {m : Choice} {σ ζ : ℝ} {x : Plane}
    (h : δ ≤ radius η ζ b m σ x) :
    safeHalf δ η b m σ (ζ,x) = half η ζ b m σ x := by
  simp [safeHalf,half,max_eq_right h]

theorem safePair_eq {m : OpenMasks b} {ζ : ℝ} {x : Plane}
    (h₀ : δ ≤ radius η ζ b (openChoice m) 1 x)
    (h₁ : δ ≤ secondDen δ η b m (ζ,x)) :
    safePair δ η b m (ζ,x) = next η ζ b m x := by
  unfold safePair next
  rw [safeHalf_eq h₀, safeHalf_eq]
  simpa only [secondDen, safeHalf_eq h₀] using h₁

def Qbox (ζ₀ : ℝ) := Icc (ζ₀-1) (ζ₀+1)

def WithTrace (η ζ₀ δ : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3) (K : Set Plane)
    (w : Fin n → OpenMasks b) (ex : ℝ × Plane)
    (q : Qbox ζ₀) (z : Fin (n+1) → K) : Prop :=
  |(q:ℝ)-ζ₀| ≤ ex.1 ∧ dist (z 0 : Plane) ex.2 ≤ ex.1 ∧
  ∀ i : Fin n,
    δ ≤ radius η q b (openChoice (w i)) 1 (z i.castSucc) ∧
    δ ≤ secondDen δ η b (w i) (q,z i.castSucc) ∧
    dist (z i.succ : Plane) (safePair δ η b (w i) (q,z i.castSucc)) ≤ ex.1 ∧
    ∀ j : Site, H j=0 → badness b (w i) j (z i.castSucc) ≤ ex.1

/-- A single common start box, a fixed sector alphabet and mobile
curvature and guards. Different words may have different witnesses,
including different perturbed paths. -/
def perturbStarts (η ζ₀ δ : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3) (K : Set Plane)
    (w : Fin n → OpenMasks b) : Set (ℝ × Plane) :=
  {ex | ∃ (q : Qbox ζ₀) (z : Fin (n+1) → K), WithTrace η ζ₀ δ b K w ex q z}

def perturbedWords (η ζ₀ δ : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3) (K : Set Plane)
    (n : ℕ) (ex : ℝ × Plane) : Finset (Fin n → OpenMasks b) :=
  univ.filter fun w => ex ∈ perturbStarts η ζ₀ δ b K w

theorem perturbStarts_closed (hδ : 0<δ) (hK : IsCompact K) (w : Fin n → OpenMasks b) :
    IsClosed (perturbStarts η ζ₀ δ b K w) := by
  letI : CompactSpace (Qbox ζ₀) := isCompact_iff_compactSpace.mp isCompact_Icc
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let T := (ℝ × Plane) × (Qbox ζ₀ × (Fin (n+1) → K))
  let Q (u : T) : ℝ := u.2.1
  let Z (i : Fin (n+1)) (u : T) : Plane := u.2.2 i
  have hQ : Continuous Q := continuous_subtype_val.comp continuous_snd.fst
  have hZ (i : Fin (n+1)) : Continuous (Z i) :=
    continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd.snd)
  have hR : Continuous (fun u : T => u.1.1) := continuous_fst.fst
  let S : Set T := {u | WithTrace η ζ₀ δ b K w u.1 u.2.1 u.2.2}
  have hcGate (i : Fin n) (j : Site) :
      IsClosed {u : T | badness b (w i) j (Z i.castSucc u) ≤ u.1.1} :=
    by
        apply isClosed_le (α:=ℝ) (β:=T) (f:=fun u => badness b (w i) j (Z i.castSucc u))
          (g:=fun u => u.1.1) _ hR
        exact (badness_cont b (w i) j).comp (hZ i.castSucc)
  have hcGates (i : Fin n) :
      IsClosed {u : T | ∀ j : Site, H j=0 → badness b (w i) j (Z i.castSucc u) ≤ u.1.1} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun j => isClosed_iInter fun _ => hcGate i j
  have hcA (i : Fin n) :
      IsClosed {u : T | δ ≤ radius η (Q u) b (openChoice (w i)) 1 (Z i.castSucc u)} :=
    isClosed_le continuous_const ((radius_cont η b (openChoice (w i)) 1).comp (hQ.prodMk (hZ i.castSucc)))
  have hcB (i : Fin n) :
      IsClosed {u : T | δ ≤ secondDen δ η b (w i) (Q u,Z i.castSucc u)} :=
    isClosed_le continuous_const ((secondDen_cont hδ η b (w i)).comp (hQ.prodMk (hZ i.castSucc)))
  have hcC (i : Fin n) :
      IsClosed {u : T | dist (Z i.succ u) (safePair δ η b (w i) (Q u,Z i.castSucc u)) ≤ u.1.1} :=
    isClosed_le ((hZ i.succ).dist ((safePair_cont hδ η b (w i)).comp
      (hQ.prodMk (hZ i.castSucc)))) hR
  have hS : IsClosed S := by
    unfold S WithTrace
    rw [Set.setOf_and,Set.setOf_and]
    apply (isClosed_le (hQ.sub continuous_const).abs hR).inter
    apply (isClosed_le ((hZ 0).dist continuous_fst.snd) hR).inter
    rw [Set.setOf_forall]
    apply isClosed_iInter
    intro i
    rw [Set.setOf_and,Set.setOf_and,Set.setOf_and]
    exact (hcA i).inter ((hcB i).inter ((hcC i).inter (hcGates i)))
  have he : perturbStarts η ζ₀ δ b K w = (Prod.fst : T → ℝ × Plane) '' S := by
    ext ex
    exact ⟨fun ⟨q,z,h⟩ => ⟨(ex,q,z),h,rfl⟩,
      fun ⟨⟨p,q,z⟩,h,he⟩ => ⟨q,z,he ▸ h⟩⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ hS

end MAIS.CoinLine.ParityChart.B5
