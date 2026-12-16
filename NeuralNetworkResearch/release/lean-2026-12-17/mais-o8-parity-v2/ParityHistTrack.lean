import ParityHistStay
/-! Exact closed-band exhaustion. The moving endpoint never imposes a
spurious early failure. The true intersection includes both boundary
levels, which can subsequently be restricted after proving absolute continuity. -/
noncomputable section
namespace MAIS.CoinLine.Parity.History
open Set Metric Finset
variable {ι : Type} {D : Dynamics ι} {n : ℕ} {r s : ℝ} {y : Plane}
  {w : Fin n → ι} {z : ListOf n}

open MeasureTheory Filter
open scoped ENNReal NNReal Classical
variable [Fintype ι] {P : Guard ι} {T U : Set ℝ}

open scoped Topology
variable {a b : ℝ} {f : ℕ → Base → ℝ} {l : Base → ℝ} {v : Base}

open scoped Topology

def actualBand (D : Dynamics ι) (P : Guard ι) (r a b : ℝ) (n : ℕ) :=
  every D P (window D r a b n) r n

def idealBand (D : Dynamics ι) (P : Guard ι) (r a b : ℝ) (n : ℕ) :=
  survive D P (window D r a b n) n

theorem window_zero (D : Dynamics ι) (hr : 0 ≤ r) (a b : ℝ) (n : ℕ) :
    Set.Icc a b ⊆ window D r a b n := by
  rw [← window_iInter D hr]
  exact iInter_subset _ n

theorem actual_inter (W : Patch D P T r) (hs : window D r a b 0 ⊆ T)
    (hf : agrees D P r f)
    (hl : ∀ x ∈ forever D P r, Tendsto (fun n => f n x) atTop (𝓝 (l x))) :
    Antitone (actualBand D P r a b) ∧
    (⋂ n, actualBand D P r a b n) = forever D P r ∩ l ⁻¹' Set.Icc a b := by
  have e : actualBand D P r a b =
      fun n => alive D P r n ∩ (f n) ⁻¹' window D r a b n := by
    funext n
    exact every_iff_alive hf (W.narrow measurableSet_Icc
      ((window_mono D W.room.1.1 a b (Nat.zero_le n)).trans hs)).room n
  rw [e]
  refine ⟨band_antitone W.good hf a b,?_⟩
  ext x
  rw [Set.mem_iInter]
  constructor
  · intro h
    have hx : x ∈ forever D P r := Set.mem_iInter.mpr (fun n => (h n).1)
    exact ⟨hx,(band_iff W.good hf hx (hl x hx) a b).mp (fun n => (h n).2)⟩
  · rintro ⟨hx,ht⟩ n
    exact ⟨Set.mem_iInter.mp hx n, (band_iff W.good hf hx (hl x hx) a b).mpr ht n⟩

theorem ideal_inter (D : Dynamics ι) (P : Guard ι) (hr : 0 ≤ r) (a b : ℝ) :
    Antitone (idealBand D P r a b) ∧
    (⋂ n, idealBand D P r a b n) = forever D P 0 ∩ Prod.fst ⁻¹' Set.Icc a b := by
  simp only [idealBand,survive_alive]
  constructor
  · intro j n hj x hx
    change x ∈ survive D P (window D r a b n) n at hx
    change x ∈ survive D P (window D r a b j) j
    exact ⟨window_mono D hr a b hj hx.1,alive_anti D P 0 hj hx.2⟩
  · ext x
    rw [Set.mem_iInter]
    constructor
    · intro h
      refine ⟨Set.mem_iInter.mpr (fun n => (h n).1),?_⟩
      rw [← window_iInter D hr]
      exact Set.mem_iInter.mpr (fun n => (h n).2)
    · rintro ⟨hx,ht⟩ n
      exact ⟨Set.mem_iInter.mp hx n,window_zero D hr a b n ht⟩

theorem actual_band_m (W : Patch D P T r) (hs : window D r a b 0 ⊆ T) (n : ℕ) :
    MeasurableSet (actualBand D P r a b n) :=
  every_m (W.narrow measurableSet_Icc
    ((window_mono D W.room.1.1 a b (Nat.zero_le n)).trans hs)) n

theorem ideal_band_m (W : Patch D P T r) (hs : window D r a b 0 ⊆ T) (n : ℕ) :
    MeasurableSet (idealBand D P r a b n) :=
  survive_m (W.narrow measurableSet_Icc
    ((window_mono D W.room.1.1 a b (Nat.zero_le n)).trans hs)) n

end MAIS.CoinLine.Parity.History

