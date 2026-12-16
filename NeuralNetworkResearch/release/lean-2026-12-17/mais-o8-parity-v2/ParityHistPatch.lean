import ParityHistMeasurable
/-! A single finite deterministic guard system: the hypotheses are
all one-step controls, an affine strip cost, and the C.4 count of
possible *accepted* prefixes in the two systems. -/
noncomputable section
namespace MAIS.CoinLine.Parity.History
open Set Metric Finset
variable {ι : Type} {D : Dynamics ι} {n : ℕ} {r s : ℝ} {y : Plane}
  {w : Fin n → ι} {z : ListOf n}

open MeasureTheory
open scoped ENNReal Classical
variable [Fintype ι] {P : Guard ι} {T : Set ℝ}

structure Patch (D : Dynamics ι) (P : Guard ι) (T : Set ℝ) (r : ℝ) where
  good : Local D
  hk : 0 ≤ D.k
  C : ℝ
  ξ : ℝ
  ctrl : InverseControl D C ξ
  G : Cone D
  borel : BorelData D P
  unique : UniqueGuards P
  ht : MeasurableSet T
  room : Room D r T
  strip : ℝ → Set Plane
  ms : ∀ t, MeasurableSet (strip t)
  close : GuardsClose D P C ξ strip
  b : ℝ
  F : ℝ
  H : ℝ
  γ : ℝ
  hb : 0 ≤ b
  hf : 0 ≤ F
  hh : 0 ≤ H
  hg : 0 ≤ γ
  hg' : γ < 1
  hcost : ∀ s ∈ T, ∀ a v, v ∈ slab D → v.1 = 0 → v.2.1 = s →
    |(base (G.P a v) 0).det|⁻¹ ≤ b
  hs : ∀ t ∈ Icc 0 r, volume (strip t) ≤ ENNReal.ofReal (F*t)
  countR : ∀ n, Budget D (Finset.univ : Finset (Fin n → ι)) (cell D P r T) b H γ
  count0 : ∀ n, Budget D (Finset.univ : Finset (Fin n → ι)) (cell D P 0 T) b H γ

def mass (n : ℕ) (E : (Fin n → ι) → Set Base) := ∑ w, volume (E w)

def every (D : Dynamics ι) (P : Guard ι) (T : Set ℝ) (r : ℝ) (n : ℕ) :=
  ⋃ w : Fin n → ι, cell D P r T w

theorem sum_actual (M : BorelData D P) (hp : UniqueGuards P) (hr : Room D r T)
    (ht : MeasurableSet T) (n : ℕ) :
    mass n (cell D P r T) = volume (every D P T r n) := by
  have hd : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n → ι)) :
      Set (Fin n → ι)) (cell D P r T) := by
    intro w _ u _ hne
    apply Set.disjoint_left.mpr
    intro v hv hv'
    exact hne (suffix_unique hp (fun i hi => False.elim (Nat.not_lt_zero _ hi))
      hv.2.2 hv'.2.2)
  simpa [every,mass] using
    (measure_biUnion_finset (μ:=volume) hd (fun w _ => cell_m M hr ht w)).symm

theorem every_zero (L : Local D) (P : Guard ι) (T : Set ℝ) (n : ℕ) :
    every D P T 0 n = survive D P T n := by
  ext v
  constructor
  · intro h
    obtain ⟨w,hw⟩ := Set.mem_iUnion.mp h
    exact ⟨(ideal_t L hw).2,w,hw.1.1,hw.2.2⟩
  · rintro ⟨ht,w,hv,hw⟩
    have h := zero_clean_iff.mpr hv
    exact Set.mem_iUnion.mpr ⟨w,h,by
      change (run D w 0 v (Fin.last n)).2.1 ∈ T
      rw [zero_long L h]
      exact ht,hw⟩

variable (W : Patch D P T r)

theorem count_copy (W : Patch D P T r) (n : ℕ) :
    Budget D (Finset.univ : Finset (Fin n → ι)) (copyCell D P r T) W.b W.H W.γ := by
  intro i
  obtain ⟨K,hk,hm⟩ := W.countR n i
  refine ⟨K,hk,fun w hw he => hm w hw ?_⟩
  obtain ⟨v,ht⟩ := he
  obtain ⟨u,hu,_⟩ := ht.2
  exact ⟨u,hu⟩

def tailloss (W : Patch D P T r) (J : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Cost W.F W.H W.γ*r*W.γ^J) * volume T

theorem discrepancy (W : Patch D P T r) (n : ℕ) :
    mass n (copyCell D P r T) ≤ mass n (cell D P 0 T) + tailloss W 0 ∧
    mass n (cell D P 0 T) ≤ mass n (copyCell D P r T) + tailloss W 0 ∧
    ∀ J, mass n (copyCell D P r T) ≤ mass n (stays D P r T J) + tailloss W J := by
  have hstrip (j : Fin n) := W.hs _ ⟨(bounds D W.room.1.1 j.val).1,
    (bounds D W.room.1.1 j.val).2.1⟩
  have hcopy (w : Fin n → ι) := copy_m W.good W.hk W.ctrl W.G W.borel W.room W.ht w
  have hzero (w : Fin n → ι) := cell_m W.borel (room_zero W.room) W.ht w
  have hm (j : Fin n) (w : Fin n → ι) (_ : w ∈ Finset.univ) :=
    marked_m (E:=copyCell D P r T) W.borel W.ms r j (hcopy w)
  have hco (w : Fin n → ι) (_ : w ∈ Finset.univ) (v) (h : v ∈ copyCell D P r T w) :=
    copy_t W.good h
  have aux := fun J (U : (Fin n → ι) → Set Base) =>
    transfer_loss W.good W.hk W.ctrl W.G W.unique J U W.hb W.room.1.1 W.hf
      W.hh W.hg W.hg' W.hcost (count_copy W n) hstrip hm hco
  refine ⟨aux 0 _ (fun _ _ _ h => copy_upper_gate W.good W.ctrl W.close h),?_,
    fun J => aux J _ (fun _ _ _ h => copy_discard W.good W.ctrl W.close h J)⟩
  exact transfer_loss W.good W.hk W.ctrl W.G W.unique 0 _ W.hb W.room.1.1 W.hf
    W.hh W.hg W.hg' W.hcost (W.count0 n) hstrip
    (fun j w _ => marked_m (E:=cell D P 0 T) W.borel W.ms r j (hzero w))
    (fun _ _ _ h => ideal_t W.good h)
    (fun _ _ _ h => copy_lower_gate W.good W.hk W.ctrl W.close W.room h)

end MAIS.CoinLine.Parity.History

