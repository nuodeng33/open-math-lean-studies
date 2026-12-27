module

public import FixedXC.LibraryPackingGrid
public import FixedXC.LibraryPackingCode

/-! A menu with sufficiently small error must distinguish all separated
grid points using the dictionary index and the rounded coefficients. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace FixedXC.Library.Packing

private theorem separated_card {X Y E : Type} [Fintype X] [Fintype Y] [MetricSpace E]
    {ε : ℝ} (f : X → E) (g : Y → E)
    (hs : ∀ a b, a ≠ b → ε ≤ dist (f a) (f b))
    (hc : ∀ a, ∃ y, dist (f a) (g y) < ε/2) :
    Fintype.card X ≤ Fintype.card Y := by
  choose u hu using hc
  apply Fintype.card_le_of_injective u
  intro a b he
  by_contra h
  have ha := hu a
  rw [he] at ha
  linarith only [hs a b h, dist_triangle_right (f a) (f b) (g (u b)), ha, hu b]

variable {n s w : ℕ} {K : Set (Fin n → ℝ)}

/-- If the error times q is small, the q^s grid injects into j*(C*q)^w codes. -/
theorem capacity (hc : IsCompact K) (hv : Convex ℝ K) (hr : Set.finrank ℝ K = s)
    (hw : w < s) :
    ∃ C : ℕ, 0 < C ∧ ∃ c : ℝ, 0 < c ∧ ∀ j : ℕ, 1 ≤ j → ∀ q : ℕ, 0 < q →
      (q : ℝ) * error K w j < c → q^(s-w) ≤ j * C^w := by
  have hs : 0 < s := (Nat.zero_le w).trans_lt hw
  obtain ⟨ε, hε, hgrid⟩ := grid hv hr hs
  obtain ⟨N,hN⟩ := exists_nat_gt (4 * (w : ℝ) / ε)
  have hp : 0 < (N : ℝ) := lt_of_le_of_lt (by positivity) hN
  have hround : (w : ℝ) / N < ε / 4 := by
    rw [div_lt_iff₀ hp]
    linarith only [(div_lt_iff₀ hε).mp hN]
  refine ⟨bins s N, Nat.succ_pos _, ε / (4 * s), by positivity, fun j hj q hq hsmall ↦ ?_⟩
  obtain ⟨x,t,hx,hsep⟩ := hgrid q
  obtain ⟨D,hD⟩ := attain hc w hj
  let g (y : Fin j × (Fin w → Fin (bins s N * q))) := proxy N (D y.1) y.2
  have hcard : Fintype.card (Fin s → Fin q) ≤
      Fintype.card (Fin j × (Fin w → Fin (bins s N * q))) := by
    apply separated_card (fun z ↦ t z • x z) g hsep
    intro z
    obtain ⟨hz,ht,hu⟩ := hx z
    obtain ⟨i,a,ha⟩ := hD _ hz
    obtain ⟨b,hb⟩ := encode (D i) a ht.le hu hq (Nat.cast_pos.mp hp)
    refine ⟨(i,b), (dist_triangle _ (t z • PolygonXC.Dictionary.readout (D i) a) _).trans_lt ?_⟩
    rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos ht]
    change _ + dist _ (proxy N (D i) b) < _
    have hmul := mul_le_mul hu ha dist_nonneg (by positivity)
    rw [lt_div_iff₀ (by positivity)] at hsmall
    linarith only [hmul, hsmall, hb, hround]
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod] at hcard
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hq w)
  rw [← pow_add, Nat.sub_add_cancel hw.le, Nat.mul_assoc, ← mul_pow]
  exact hcard

end FixedXC.Library.Packing
