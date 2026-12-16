import ParityHistFinal
/-! A patch is fixed before a measurable terminal test is chosen.
Restriction changes no constants. -/
noncomputable section
namespace MAIS.CoinLine.Parity.History
open Set Metric Finset
variable {ι : Type} {D : Dynamics ι} {n : ℕ} {r s : ℝ} {y : Plane}
  {w : Fin n → ι} {z : ListOf n}

open MeasureTheory Filter
open scoped ENNReal NNReal Classical
variable [Fintype ι] {P : Guard ι} {T U : Set ℝ}

theorem monotone_cell (h : U ⊆ T) : cell D P r U w ⊆ cell D P r T w :=
  fun _ hv => ⟨hv.1,h hv.2.1,hv.2.2⟩

theorem monotone_budget {b H γ : ℝ} (h : U ⊆ T)
    (hB : Budget D (Finset.univ : Finset (Fin n → ι)) (cell D P r T) b H γ) :
    Budget D (Finset.univ : Finset (Fin n → ι)) (cell D P r U) b H γ := by
  intro i
  obtain ⟨K,hk,ht⟩ := hB i
  exact ⟨K,hk,fun a ha he => ht a ha (he.mono (monotone_cell h))⟩

def Patch.narrow (W : Patch D P T r) (hu : MeasurableSet U) (hs : U ⊆ T) :
    Patch D P U r where
  good := W.good
  hk := W.hk
  C := W.C
  ξ := W.ξ
  ctrl := W.ctrl
  G := W.G
  borel := W.borel
  unique := W.unique
  ht := hu
  room := ⟨W.room.1,fun s h => W.room.2 s (hs h)⟩
  strip := W.strip
  ms := W.ms
  close := W.close
  b := W.b
  F := W.F
  H := W.H
  γ := W.γ
  hb := W.hb
  hf := W.hf
  hh := W.hh
  hg := W.hg
  hg' := W.hg'
  hcost := fun s h => W.hcost s (hs h)
  hs := W.hs
  countR := fun n => monotone_budget hs (W.countR n)
  count0 := fun n => monotone_budget hs (W.count0 n)

theorem every_m (W : Patch D P T r) (n : ℕ) :
    MeasurableSet (every D P T r n) :=
  MeasurableSet.iUnion (cell_m W.borel W.room W.ht)

theorem survive_m (W : Patch D P T r) (n : ℕ) :
    MeasurableSet (survive D P T n) := by
  rw [← every_zero W.good]
  exact MeasurableSet.iUnion (cell_m W.borel (room_zero W.room) W.ht)

theorem survive_mono (D : Dynamics ι) (P : Guard ι) (h : U ⊆ T) (n : ℕ) :
    survive D P U n ⊆ survive D P T n := fun _ hv => ⟨h hv.1,hv.2⟩

def follows (D : Dynamics ι) (P : Guard ι) (r : ℝ) (T : Set ℝ) (n : ℕ) (f : Base → ℝ) :=
  ∀ (w : Fin n → ι) v, v ∈ cell D P r T w → f v = (term D w r v).1

def projected (f : Base → ℝ) (E : Set Base) : Measure ℝ :=
  Measure.map f (volume.restrict E)

theorem projected_every {f : Base → ℝ} (hm : Measurable f)
    (hf : follows D P r T n f) (hu : MeasurableSet U) :
    projected f (every D P T r n) U = volume (every D P (U ∩ T) r n) := by
  rw [projected,Measure.map_apply hm hu,Measure.restrict_apply (hm hu)]
  apply congrArg volume
  ext v
  constructor
  · rintro ⟨ha,hb⟩
    obtain ⟨w,hw⟩ := Set.mem_iUnion.mp hb
    exact Set.mem_iUnion.mpr ⟨w,hw.1,⟨hf w v hw ▸ (show f v ∈ U from ha),hw.2.1⟩,hw.2.2⟩
  · intro h
    obtain ⟨w,hw⟩ := Set.mem_iUnion.mp h
    have hv : v ∈ cell D P r T w := monotone_cell Set.inter_subset_right hw
    exact ⟨show f v ∈ U by rw [hf w v hv]; exact hw.2.1.1,Set.mem_iUnion.mpr ⟨w,hv⟩⟩

theorem projected_ideal (D : Dynamics ι) (P : Guard ι) (T : Set ℝ) (n : ℕ)
    (hu : MeasurableSet U) :
    projected Prod.fst (survive D P T n) U = volume (survive D P (U ∩ T) n) := by
  rw [projected,Measure.map_apply measurable_fst hu,Measure.restrict_apply (measurable_fst hu)]
  apply congrArg volume
  ext v
  exact ⟨fun h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩,fun h => ⟨h.1.1,h.1.2,h.2⟩⟩

end MAIS.CoinLine.Parity.History

