import ParityHistGuard
/-! C.8 for one last index in an arbitrary parameter patch and
arbitrary measurable accepted cells. Only the eligible prefixes
through this cut and the one-step strip size enter the bound. -/
noncomputable section
namespace MAIS.CoinLine.Parity.History
open Set Metric Finset
variable {ι : Type} {D : Dynamics ι} {n : ℕ} {r s : ℝ} {y : Plane}
  {w : Fin n → ι} {z : ListOf n}

open MeasureTheory
open scoped ENNReal Classical
variable {C ξ : ℝ} {P : Guard ι} {strip : ℝ → Set Plane}

theorem zero_long (L : Local D) {v : Base} (h : v ∈ clean D w 0) (i : Fin (n+1)) :
    (run D w 0 v i).2.1 = v.1 := by
  have hs (j : Fin (n+1)) := (path_zero L h.2 (clean_path h) j).2
  exact (hs i).trans (hs 0).symm

theorem strip_charge (j : ℕ) {N : ℕ} {b d T c γ : ℝ} (hb : 0 ≤ b)
    (hr : 0 ≤ r) (hd : 0 ≤ d) (ht : 0 ≤ T)
    (hcount : (N:ℝ) * b^j * d^j ≤ c * γ^j)
    (A : Set ℝ) {B : Set Plane} (hs : volume B ≤ ENNReal.ofReal (T*(r*d^j))) :
    (N:ℝ≥0∞) * (ENNReal.ofReal (b^j) * volume (A ×ˢ B)) ≤
      ENNReal.ofReal (T*c*r * γ^j) * volume A := by
  rw [Measure.volume_eq_prod,Measure.prod_prod]
  refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl hs))).trans ?_
  have ht' : (N:ℝ) * b^j * (T*(r*d^j)) ≤ T*c*r*γ^j := by
    calc
      _ = (T*r) * ((N:ℝ)*b^j*d^j) := by ring
      _ ≤ (T*r) * (c*γ^j) := mul_le_mul_of_nonneg_left hcount (by positivity)
      _ = _ := by ring
  refine le_trans ?_ (mul_le_mul' (ENNReal.ofReal_le_ofReal ht') le_rfl)
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (N:ℝ)*b^j),
    ENNReal.ofReal_mul (by positivity : 0 ≤ (N:ℝ)),ENNReal.ofReal_natCast]
  apply le_of_eq; ac_rfl

theorem C8 (L : Local D) (hk : 0 ≤ D.k) (c : InverseControl D C ξ)
    (G : Cone D) (hp : UniqueGuards P) {j : Fin n}
    (K : Finset (Fin (j.val+1) → ι)) (A : Finset (Fin n → ι))
    (E : (Fin n → ι) → Set Base) (T : Set ℝ) {b F H γ : ℝ}
    (hb : 0 ≤ b) (hr : 0 ≤ r) (hf : 0 ≤ F)
    (hcost : ∀ s ∈ T, ∀ a v, v ∈ slab D → v.1 = 0 → v.2.1 = s →
      |(base (G.P a v) 0).det|⁻¹ ≤ b)
    (hcount : (K.card:ℝ) * b^j.val * D.ρ^j.val ≤ H * γ^j.val)
    (hstrip : volume (strip (bound D r j.val)) ≤ ENNReal.ofReal (F * bound D r j.val))
    (hkf : ∀ w ∈ A, cut w j.isLt ∈ K)
    (hmeas : ∀ w ∈ A, MeasurableSet (E w))
    (he : ∀ w ∈ A, ∀ v ∈ E w, v ∈ clean D w 0 ∧ v.1 ∈ T ∧ mark D P strip w r v j) :
    ∑ w ∈ A, volume (E w) ≤ ENNReal.ofReal (F*H*r * γ^j.val) * volume T := by
  refine le_trans ?_ (strip_charge j.val hb hr D.hρ hf hcount T hstrip)
  refine suffix_group L hk c G hp (Nat.le_succ _) j.isLt K A E _ hb
    (fun _ h => hcost _ h.1) hkf hmeas ?_
  intro w hw v hv
  obtain ⟨hz,ht,hs,hu⟩ := he w hw v hv
  exact ⟨hz,hu,⟨(zero_long L hz _).symm ▸ ht,hs⟩⟩

end MAIS.CoinLine.Parity.History

