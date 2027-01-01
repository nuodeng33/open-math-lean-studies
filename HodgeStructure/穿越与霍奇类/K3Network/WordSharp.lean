import WordLayer

namespace KSPrice

variable {K F : Type} [CommRing K] [CommRing F] [IsDomain F]
variable {I : Type} [DecidableEq I] [Fintype I] {k r : ℕ}

/-- The lower calculation takes a single local unit coefficient of the
    first layer. One tests its product together with integral filler slots. -/
theorem sharp (L : Subring K) (φ : L →+* F) (π u a : L) (e : ℕ)
    (hπ : φ π = 0) (hu : φ u ≠ 0) (ha : φ a ≠ 0) (y : K)
    (hy : (π:K)^e * y = u) (hr : 0 < r) (t : Fin r ↪ I)
    (v : Fin r → I → K) (hv : ∀ i j, (π:K)^e * v i j ∈ L)
    (x : (Fin k → I) → K) (hx : ∀ w, x w ∈ L)
    (z : (Fin k → I) → K)
    (hz : ∀ i, transform (rowChange (t i) (v i)) x = z)
    (hw : ∃ w, z w = (a:K)*y^(k/r)) (d : ℕ) :
    (∀ w, (π:K)^d * z w ∈ L) ↔ e*(k/r) ≤ d := by
  constructor
  · intro h
    obtain ⟨w,hw⟩ := hw
    have he := h w
    rw [hw, ← mul_assoc] at he
    exact le_of_not_gt (fun hl => leadingUnit L φ π u a e (k/r) hπ hu ha y hy d hl he)
  · intro hd w
    have he := uniform L π e hr t v hv x hx z hz w
    rw [← Nat.sub_add_cancel hd, pow_add, mul_assoc]
    exact L.mul_mem (L.pow_mem π.property _) he

/-- On the difference from an integral tensor the same negative order
survives when the first layer has a strictly positive pole. -/
theorem subtractIntegral (L : Subring K) (φ : L →+* F) (π u a b : L) (e m : ℕ)
    (hπ : φ π = 0) (hu : φ u ≠ 0) (ha : φ a ≠ 0)
    (y : K) (hy : (π:K)^e * y = u) (d : ℕ) (hd : d < e*m) :
    (π:K)^d * ((a:K)*y^m-(b:K)) ∉ L := by
  intro h
  have hb := L.mul_mem (L.pow_mem π.property d) b.property
  rw [mul_sub,← mul_assoc] at h
  have ht := L.add_mem h hb
  rw [sub_add_cancel] at ht
  exact leadingUnit L φ π u a e m hπ hu ha y hy d hd ht

end KSPrice