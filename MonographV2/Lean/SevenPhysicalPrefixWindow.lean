import SevenPhysicalPrefixEvent
import SevenActualPrefixWindow
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 2000000

/-- Materialized original 36 sorted physical rows; rows outside the
literal list are zero exactly as in the previous prefix representation. -/
def actualPhysicalPrefixRows (z:Fin 36→ℝ) (j:ℕ) : ℝ :=
  if h:slots.idxOf j<36 then z ⟨slots.idxOf j,h⟩ else 0

private theorem descGet_ge (n:ℕ) (x:DescPrefix n) (k:ℕ) (hk:n≤k) :
    descGet n x k=0 := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    unfold descGet
    rw [ite_eq_right (by omega : k≠n)]
    exact ih x.1 (by omega)

theorem actualPhysicalPrefixRows_eq (z:Fin 36→ℝ) :
    descY 36 ((descEquiv 36).symm z)=actualPhysicalPrefixRows z := by
  funext j
  unfold actualPhysicalPrefixRows descY
  split
  · rename_i h
    have hh := descEquiv_read 36 ((descEquiv 36).symm z) (⟨slots.idxOf j,h⟩:Fin 36)
    rw [MeasurableEquiv.apply_symm_apply] at hh
    exact hh.symm
  · rename_i h
    exact descGet_ge _ _ _ (by omega)

/-- Actual membership in the normalized physical event implies the
published simultaneous window, including both extra rows and genuine
odd-row division. This joins the measure result to the circuit input
windows without any abstract prefix premise. -/
theorem actualPhysicalPrefix_coneWindow (n k:ℕ) (c γ Δ q t κ:ℝ)
    (hn:0<n) (ht0:0<t) (ht:t≤(A:ℝ)*n/B)
    (hk:(k:ℝ)/2880≤κ) (hq0:0≤q) (hq:q≤1)
    (hγ:|γ|=t^2) (z:Fin 36→ℝ)
    (hz:z∈actualFinPrefixGood n k c γ Δ) :
    (∀ j∈slots, |(sevenActualBlock (actualPhysicalPrefixRows z) c γ Δ j).coeff (j/2) /
      (if j%2=0 then 1 else γ)|≤((1123/100:ℝ)*κ/t)^e j) ∧
    t^7≤((1123/100:ℝ)*κ)^3 ∧ q*t^8/22≤((1123/100:ℝ)*κ)^4 := by
  have he:extra n k=true := by
    by_contra h
    have h' : extra n k=false := Bool.eq_false_of_not_eq_true h
    simp [actualFinPrefixGood,h'] at hz
  have hx: (descEquiv 36).symm z∈descPrefixGood (actualPrefixShift c γ Δ) (roundedPrefixRadius n k) 36 := by
    simpa [actualFinPrefixGood,he] using hz
  have hc:=actualPrefix_coneWindow n k c γ Δ q t κ hn ht0 ht hk hq0 hq hγ he _ hx
  rw [actualPhysicalPrefixRows_eq] at hc
  exact hc

#print axioms actualPhysicalPrefixRows_eq
#print axioms actualPhysicalPrefix_coneWindow
end
end ChapterSixVolume
