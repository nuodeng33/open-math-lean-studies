import SevenAnchorChartImage
import SevenAnchorTieProduct
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 2500000

/-- The true sign and maximizing anchor region in the original physical
coordinate order, obtained by a single coordinate permutation. -/
def originalAnchorRegion {n:ℕ} (w:Fin (n+1)→ℕ) (a:Fin (n+1)) (σ:ℝ) :
    Set (Fin (n+1)→ℝ) :=
  {y | (fun i=>y (Equiv.swap 0 a i)) ∈
    anchorChartRegion (fun i=>w (Equiv.swap 0 a i)) σ}

private theorem originalWeightedRadius_nonneg {n:ℕ} (w:Fin (n+1)→ℕ) (y:Fin (n+1)→ℝ) (a:Fin (n+1)) :
    0≤originalWeightedRadius w y a := Real.rpow_nonneg (abs_nonneg _) _

/-- Every nonzero unit-cube point without weighted ties belongs to a
genuine chart determined by its strict maximizing index and sign. -/
theorem originalAnchor_cover {n:ℕ} (w:Fin (n+1)→ℕ) (hw:∀i,0<w i)
    (y:Fin (n+1)→ℝ) (hy:∀i,|y i| ≤ 1) (hnz:∃ i,y i≠0)
    (hties:∀ a b,b ≠ a → originalWeightedRadius w y a≠originalWeightedRadius w y b) :
    ∃ a:Fin (n+1),∃ σ:ℝ, |σ| = 1 ∧ y∈originalAnchorRegion w a σ := by
  obtain ⟨a,_,ha⟩ := Finset.exists_max_image Finset.univ (originalWeightedRadius w y)
    (Finset.univ_nonempty)
  have hmax : ∀ i, originalWeightedRadius w y i≤originalWeightedRadius w y a :=
    fun i=>ha i (Finset.mem_univ _)
  obtain ⟨j,hj⟩:=hnz
  have hjp:0<originalWeightedRadius w y j := Real.rpow_pos_of_pos (abs_pos.mpr hj) _
  have hap:0<originalWeightedRadius w y a:=hjp.trans_le (hmax j)
  have hya:0 < |y a| := by
    rw [←originalWeightedRadius_pow w y a (hw a)]
    exact pow_pos hap _
  let σ:ℝ:=if 0≤y a then 1 else -1
  have hσ:|σ| = 1 := by unfold σ; split <;> norm_num
  have hsign:y a=σ * |y a| := by
    unfold σ
    split
    · rename_i h; rw [abs_of_nonneg h,one_mul]
    · rename_i h; rw [abs_of_neg (lt_of_not_ge h)]; ring
  refine ⟨a,σ,hσ,?_⟩
  let e:=Equiv.swap (0:Fin (n+1)) a
  have he:e 0=a:=by simp [e]
  have hr:anchorRadius (fun i=>w (e i)) (fun i=>y (e i))=originalWeightedRadius w y a := by
    unfold anchorRadius originalWeightedRadius
    change |y (e 0)|^((w (e 0):ℝ)⁻¹)=|y a|^((w a:ℝ)⁻¹)
    rw [he]
  change y (e 0)=σ * |y (e 0)| ∧ 0 < |y (e 0)| ∧ |y (e 0)| ≤ 1 ∧
    ∀ i:Fin (n+1),i ≠ 0 → |y (e i)| < (anchorRadius (fun i=>w (e i)) (fun i=>y (e i)))^w (e i)
  rw [he]
  refine ⟨hsign,hya,hy a,?_⟩
  intro i hi
  have hia:e i≠a := by
    intro hh
    apply hi
    apply e.injective
    rw [hh,he]
  have hlt:originalWeightedRadius w y (e i)<originalWeightedRadius w y a :=
    lt_of_le_of_ne (hmax (e i)) (Ne.symm (hties a (e i) hia))
  rw [hr,←originalWeightedRadius_pow w y (e i) (hw (e i))]
  exact pow_lt_pow_left₀ hlt (originalWeightedRadius_nonneg w y _) (hw _).ne'

/-- Membership of a chart implies its anchor is strictly larger than every
other weighted radius. Hence finite anchor charts cannot share a point
unless the maximizing indices agree. -/
theorem originalAnchor_strict_max {n:ℕ} (w:Fin (n+1)→ℕ) (hw:∀i,0<w i)
    (y:Fin (n+1)→ℝ) (a:Fin (n+1)) (σ:ℝ) (h:y∈originalAnchorRegion w a σ) :
    ∀ b≠a,originalWeightedRadius w y b<originalWeightedRadius w y a := by
  intro b hb
  let e:=Equiv.swap (0:Fin (n+1)) a
  have he:e 0=a:=by simp [e]
  let i:=e.symm b
  have hei:e i=b:=e.apply_symm_apply b
  have hi:i≠0:=by intro h0; apply hb; rw [←hei,h0,he]
  have hr:anchorRadius (fun i=>w (e i)) (fun i=>y (e i))=originalWeightedRadius w y a := by
    unfold anchorRadius originalWeightedRadius
    change |y (e 0)|^((w (e 0):ℝ)⁻¹)=|y a|^((w a:ℝ)⁻¹)
    rw [he]
  change y (e 0)=σ * |y (e 0)| ∧ 0 < |y (e 0)| ∧ |y (e 0)| ≤ 1 ∧
    (∀ i:Fin (n+1),i ≠ 0 → |y (e i)| < (anchorRadius (fun i=>w (e i)) (fun i=>y (e i)))^w (e i)) at h
  have hlt := h.2.2.2 i hi
  rw [hr,hei,←originalWeightedRadius_pow w y b (hw b)] at hlt
  exact lt_of_pow_lt_pow_left₀ _ (originalWeightedRadius_nonneg w y a) hlt

#print axioms originalAnchor_cover
#print axioms originalAnchor_strict_max
end
end ChapterSixVolume
