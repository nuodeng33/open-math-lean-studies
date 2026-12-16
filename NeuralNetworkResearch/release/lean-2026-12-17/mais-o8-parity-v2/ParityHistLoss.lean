import ParityHistTail
/-! An explicit finite prefix budget implies an exponentially small
discarded measure for every tail without a bound on the suffix length. -/
noncomputable section
namespace MAIS.CoinLine.Parity.History
open Set Metric Finset
variable {ι : Type} {D : Dynamics ι} {n : ℕ} {r s : ℝ} {y : Plane}
  {w : Fin n → ι} {z : ListOf n}

open MeasureTheory
open scoped ENNReal Classical
variable {C ξ : ℝ} {P : Guard ι} {strip : ℝ → Set Plane} {T : Set ℝ}
  {E : (Fin n → ι) → Set Base} {A : Finset (Fin n → ι)} {F H b γ : ℝ}

def marked (D : Dynamics ι) (P : Guard ι) (strip : ℝ → Set Plane)
    (r : ℝ) (E : (Fin n → ι) → Set Base) (j : Fin n) (w : Fin n → ι) :=
  E w ∩ {v | mark D P strip w r v j}

def Budget (D : Dynamics ι) (A : Finset (Fin n → ι)) (E : (Fin n → ι) → Set Base)
    (b H γ : ℝ) : Prop := ∀ j : Fin n, ∃ K : Finset (Fin (j.val+1) → ι),
      (K.card:ℝ) * b^j.val * D.ρ^j.val ≤ H * γ^j.val ∧
      ∀ w ∈ A, (E w).Nonempty → cut w j.isLt ∈ K

theorem marked_cost (L : Local D) (hk : 0 ≤ D.k) (c : InverseControl D C ξ)
    (G : Cone D) (hp : UniqueGuards P) (j : Fin n)
    (hb : 0 ≤ b) (hr : 0 ≤ r) (hf : 0 ≤ F)
    (hcost : ∀ s ∈ T, ∀ a v, v ∈ slab D → v.1 = 0 → v.2.1 = s →
      |(base (G.P a v) 0).det|⁻¹ ≤ b)
    (hcount : Budget D A E b H γ)
    (hstrip : volume (strip (bound D r j.val)) ≤ ENNReal.ofReal (F * bound D r j.val))
    (hmeas : ∀ w ∈ A, MeasurableSet (marked D P strip r E j w))
    (he : ∀ w ∈ A, ∀ v ∈ E w, v ∈ clean D w 0 ∧ v.1 ∈ T) :
    ∑ w ∈ A, volume (marked D P strip r E j w) ≤
      ENNReal.ofReal (F*H*r * γ^j.val) * volume T := by
  obtain ⟨K,hh,ha⟩ := hcount j
  let W := A.filter (fun w => (E w).Nonempty)
  have hh' {w} (h : w ∈ W) := mem_filter.mp h
  rw [← Finset.sum_subset (show W ⊆ A from filter_subset _ _) (by
    intro w hw h
    have ht : E w = ∅ := Set.not_nonempty_iff_eq_empty.mp
      (fun he => h (mem_filter.mpr ⟨hw,he⟩))
    simp [marked,ht])]
  refine C8 L hk c G hp K W _ T hb hr hf hcost hh hstrip
    (fun w h => ha w (hh' h).1 (hh' h).2) (fun w h => hmeas w (hh' h).1) ?_
  intro w h v hv
  obtain ⟨hv1,hv2⟩ := he w (hh' h).1 v hv.1
  exact ⟨hv1,hv2,hv.2⟩

def Cost (F H γ : ℝ) := F*H/(1-γ)

theorem transfer_loss (L : Local D) (hk : 0 ≤ D.k) (c : InverseControl D C ξ)
    (G : Cone D) (hp : UniqueGuards P) (J : ℕ) (U : (Fin n → ι) → Set Base)
    (hb : 0 ≤ b) (hr : 0 ≤ r) (hf : 0 ≤ F) (hh : 0 ≤ H)
    (hg : 0 ≤ γ) (hg' : γ < 1)
    (hcost : ∀ s ∈ T, ∀ a v, v ∈ slab D → v.1 = 0 → v.2.1 = s →
      |(base (G.P a v) 0).det|⁻¹ ≤ b)
    (hcount : Budget D A E b H γ)
    (hstrip : ∀ j : Fin n, volume (strip (bound D r j.val)) ≤
      ENNReal.ofReal (F * bound D r j.val))
    (hmeas : ∀ j w, w ∈ A → MeasurableSet (marked D P strip r E j w))
    (he : ∀ w ∈ A, ∀ v ∈ E w, v ∈ clean D w 0 ∧ v.1 ∈ T)
    (hgate : ∀ w ∈ A, ∀ v ∈ E w, v ∈ U w ∨ ∃ j : Fin n, J ≤ j.val ∧
      mark D P strip w r v j) :
    ∑ w ∈ A, volume (E w) ≤ ∑ w ∈ A, volume (U w) +
      ENNReal.ofReal (Cost F H γ*r*γ^J) * volume T := by
  have ht := charge_sum hg hg' F H r hf hh hr J T A (marked D P strip r E)
    (fun j _ => marked_cost L hk c G hp j hb hr hf hcost hcount (hstrip j) (hmeas j) he)
  refine le_trans ?_ (add_le_add le_rfl ht)
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro w hw
  refine le_trans (measure_mono ?_) (measure_union_le _ _)
  intro v hv
  rcases hgate w hw v hv with hu|⟨j,hj,hm⟩
  · exact Or.inl hu
  · exact Or.inr (Set.mem_iUnion₂.mpr ⟨j,hj,hv,hm⟩)

end MAIS.CoinLine.Parity.History

