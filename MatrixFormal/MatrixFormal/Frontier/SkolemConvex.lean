import MatrixFormal.Frontier.SkolemMultiplicity
import Mathlib.Topology.Instances.Rat

/-! Positive-curvature rational windows for bounded Skolem. The oracle
can be restricted to intervals on which all zeros are nondegenerate.
The finite-dimensional input transformation is separated from the
potentially unbounded enumeration of certified windows.
-/
namespace SkolemConvex
open SkolemMultiplicity
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem curvature_eq (a : Mat ι) (u v : ι → ℝ) (r : ℕ) :
    deriv (deriv (query a u v r)) = SkolemJets.curvature (jet a u v) r := by
  have h : deriv (query a u v r) = SkolemJets.slope (jet a u v) r := by
    funext t
    rw [query_eq]
    exact (SkolemJets.hasDeriv_energy (jet_derivative a u v) r t).deriv
  rw [h]; funext t
  exact (SkolemJets.hasDeriv_slope (jet_derivative a u v) r t).deriv

theorem continuous_curvature (a : Mat ι) (u v : ι → ℝ) (r : ℕ) :
    Continuous (deriv (deriv (query a u v r))) := by
  have h (i : ℕ) : Continuous (jet a u v i) :=
    continuous_iff_continuousAt.mpr (fun t => (jet_derivative a u v i t).continuousAt)
  rw [curvature_eq]
  apply continuous_finset_sum
  intro i _
  exact continuous_const.mul ((h (i+1)).pow 2 |>.add ((h i).mul (h (i+2))))

private theorem rational_window {a b : ℚ} {t : ℝ} (ht : t ∈ Set.Icc (a:ℝ) b)
    {g : ℝ → ℝ} (hg : Continuous g) (hp : 0 < g t) :
    ∃ c d : ℚ, a ≤ c ∧ c ≤ d ∧ d ≤ b ∧ t ∈ Set.Icc (c:ℝ) d ∧
      ∀ s ∈ Set.Icc (c:ℝ) d, 0 < g s := by
  have nh : {s | 0 < g s} ∈ nhds t := (isOpen_lt continuous_const hg).mem_nhds hp
  obtain ⟨ε, he, incl⟩ := Metric.mem_nhds_iff.mp nh
  obtain ⟨l : ℚ, hl₁, hl₂⟩ := exists_rat_btwn (show t-ε < t by linarith)
  obtain ⟨r : ℚ, hr₁, hr₂⟩ := exists_rat_btwn (show t < t+ε by linarith)
  let c := max a l
  let d := min b r
  have hc : (c:ℝ) ≤ t := by simpa [c] using max_le ht.1 hl₂.le
  have hd : t ≤ (d:ℝ) := by simpa [d] using le_min ht.2 hr₁.le
  refine ⟨c,d,le_max_left _ _,by exact_mod_cast hc.trans hd,min_le_left _ _,⟨hc,hd⟩,?_⟩
  intro s hs
  apply incl
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  have hcl : (l:ℝ) ≤ c := by exact_mod_cast le_max_right a l
  have hdr : (d:ℝ) ≤ r := by exact_mod_cast min_le_right b r
  constructor <;> linarith [hs.1,hs.2]

/-- General bounded zero hitting is equivalent to the exact zero test on
some rational positive-curvature subinterval of a transformed observation,
plus a decidable finite-moment identity branch for algebraic input data. -/
theorem rational_convex_queries [Nonempty ι] (a : Mat ι) (u v : ι → ℝ) (lo hi : ℚ) :
    (∃ t ∈ Set.Icc (lo:ℝ) hi, SkolemTangencies.observation a u v t = 0) ↔
      (lo ≤ hi ∧ ∀ k < Fintype.card ι, readout u v (a^k) = 0) ∨
      ∃ r, 0 < r ∧ r < Fintype.card ι ∧ ∃ c d : ℚ, lo ≤ c ∧ c ≤ d ∧ d ≤ hi ∧
        (∀ s ∈ Set.Icc (c:ℝ) d, 0 < deriv (deriv (query a u v r)) s) ∧
        ∃ t ∈ Set.Icc (c:ℝ) d, query a u v r t = 0 := by
  constructor
  · intro h
    rcases (bounded_skolem_nondegenerate_queries a u v lo hi).mp h with h | h
    · exact Or.inl ⟨by exact_mod_cast h.1,h.2⟩
    · obtain ⟨r,hr,hrd,t,ht,hz,_,hp⟩ := h
      obtain ⟨c,d,cl,cd,dh,tw,hwin⟩ := rational_window ht (continuous_curvature a u v r) hp
      exact Or.inr ⟨r,hr,hrd,c,d,cl,cd,dh,hwin,t,tw,hz⟩
  · rintro (⟨hab,h⟩ | ⟨r,hr,_,c,d,hc,_,hd,_,t,ht,hz⟩)
    · exact ⟨lo,⟨le_refl _,by exact_mod_cast hab⟩,(identically_zero_iff a u v).2 h _⟩
    · have lo' : (lo:ℝ) ≤ c := by exact_mod_cast hc
      have hi' : (d:ℝ) ≤ hi := by exact_mod_cast hd
      refine ⟨t, ⟨lo'.trans ht.1,ht.2.trans hi'⟩,?_⟩
      rw [query_eq] at hz
      have leq : jet a u v 0 t ^ 2 ≤ SkolemJets.energy (jet a u v) r t :=
        Finset.single_le_sum (fun i _ => sq_nonneg (jet a u v i t)) (Finset.mem_range.mpr hr)
      rw [hz,jet_zero] at leq
      exact sq_eq_zero_iff.mp <| le_antisymm leq (sq_nonneg _)

/-- A positive lower enclosure at the midpoint and a Lipschitz error bound
certify the entire proposed interval before any promised oracle is invoked. -/
theorem midpoint_certificate {f : ℝ → ℝ} {a b L c : ℝ} (hL : 0 ≤ L)
    (hbound : ∀ t ∈ Set.Icc a b, |f t - f ((a+b)/2)| ≤ L * |t - (a+b)/2|)
    (hmid : c ≤ f ((a+b)/2)) (hpos : L*((b-a)/2) < c) :
    ∀ t ∈ Set.Icc a b, 0 < f t := by
  intro t ht
  have hw : |t - (a+b)/2| ≤ (b-a)/2 := abs_le.mpr (by constructor <;> linarith [ht.1,ht.2])
  have h := (abs_le.mp ((hbound t ht).trans (mul_le_mul_of_nonneg_left hw hL))).1
  linarith

#print axioms rational_convex_queries
#print axioms midpoint_certificate
end
end SkolemConvex
