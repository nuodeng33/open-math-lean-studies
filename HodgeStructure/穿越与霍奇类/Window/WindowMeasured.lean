import WindowHankel
import LogRank.LiftSchedule

open LogRank LogRank.Jet LogRank.Square LogRank.NilTest LogRank.Compression
open scoped Classical
noncomputable section
namespace OrderWindow
namespace Measured

variable {X Z : Type} [Fintype Z] {d s k : ℕ} {η C : ℝ}

def orderEnergy (H : Op Z d) (p : Key Z d → ℝ) (t : ℕ) : ℝ :=
  en (Square.read H (concat p p) t)

theorem exhausted (H : Op Z d) (p : Key Z d → ℝ)
    (hz : ∀ i, H (empty Z d) i = 0) (hp : DegreeLE p s)
    {t : ℕ} (ht : s+s < t) : orderEnergy H p t = 0 := by
  rw [orderEnergy, read_degree H hz _ (fun a ha => hp.concat hp a (ht.trans_le ha)),
      en, zero_dotProduct]

structure EndPoint (s n : ℕ) (y : ℕ → ℝ) : Prop where
  lo : s < n
  hi : n ≤ s+s
  last : y n ≠ 0
  tail : ∀ t, n < t → y t = 0
  full : (table y 1 n).rank = n
  fails : ∀ (S : Finset ℝ), 0 ∉ S → ∀ w : ℝ → ℝ,
    ¬ ∀ j ≤ S.card, y (n+j) = ∑ x ∈ S, w x*x^(n+j)

theorem find_last {y : ℕ → ℝ} {t : ℕ} (ht : s < t) (ht' : t ≤ s+s) (hv : 0 < y t)
    (hz : ∀ m, s+s < m → y m = 0) : ∃ n, EndPoint s n y := by
  let T := (Finset.range (s+s+1)).filter fun m => y m ≠ 0
  have hm : t ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hv.ne'⟩
  have H : T.Nonempty := ⟨t,hm⟩
  let n := T.max' H
  have hl : t ≤ n := T.le_max' _ hm
  obtain ⟨hb,hn⟩ := Finset.mem_filter.mp (T.max'_mem H)
  have hb' : n < s+s+1 := Finset.mem_range.mp hb
  have he : ∀ m, n < m → y m = 0 := by
    intro m h
    by_cases hu : s+s < m
    · exact hz m hu
    by_contra hv'
    have hm' : m ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hv'⟩
    exact h.not_ge (T.le_max' _ hm')
  exact ⟨n, ht.trans_le hl, by omega, hn, he, terminal_rank _ hn he,
    terminal_no_modes hn he⟩

theorem gap_rank {z : X → Z → ℝ} {x : X} {p v : Key Z d → ℝ}
    (hg : InverseGap z x s C η p v) :
    ∃ H : Op Z d, Moment.Contractive H ∧ Jet.F z x * H = H ∧
      (∃ t, s < t ∧ t ≤ s+s ∧ η^2*(1+Angle.mass H) < orderEnergy H p t) ∧
      ∃ n, EndPoint s n (orderEnergy H p) := by
  obtain ⟨t,ht,ht',H,hH,he,hv⟩ := hg.late
  have ha : 0 < η^2*(1+Angle.mass H) :=
    mul_pos (pow_pos hg.accuracy _) (add_pos_of_pos_of_nonneg one_pos (Angle.mass_nn H))
  have hz (i) : H (empty Z d) i = 0 := by
    rw [← he]
    exact F_empty z x (H.col i)
  exact ⟨H,hH,he,⟨t,ht,ht',hv⟩,find_last ht ht' (ha.trans hv)
    (fun _ h => exhausted H p hz hg.degree h)⟩

/-- An actual family from LogRank.LiftInv at the pinned revision, not a free sequence. -/
theorem family (hs : 1 ≤ s) (hk : 2*s ≤ k+1) (hC : 0 < C) :
    let I := Fin (2^(s-1))
    let Z := Key I (2^s)
    ∃ (ξ τ : ℝ) (p v : Key Z (2*k) → ℝ) (H : Op Z (2*k)),
      let z := lifted I (2^s) ξ τ
      InverseGap z ∅ s C (ξ^(2*k)) p v ∧
      Moment.Contractive H ∧ Jet.F z ∅ * H = H ∧
      (∃ t, s < t ∧ t ≤ s+s ∧ (ξ^(2*k))^2*(1+Angle.mass H) < orderEnergy H p t) ∧
      ∃ n, EndPoint s n (orderEnergy H p) := by
  obtain ⟨ξ,τ,_,_,_,_,_,_,p,v,_,hg⟩ := linear_inverse_obstruction hs hk hC
  obtain ⟨H,h⟩ := gap_rank hg
  exact ⟨ξ,τ,p,v,H,hg,h⟩

end Measured

end OrderWindow
end
