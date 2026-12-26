import Component
open Set Filter Topology Polynomial SignBudget
open scoped BigOperators
namespace MF01.General
noncomputable section
set_option linter.unusedSectionVars false
abbrev Coeff (n : ℕ) := Fin (n+1) → ℝ
abbrev Gap := {d : ℝ // 0 < d ∧ d < 1}
def scalarEvalVec {n : ℕ} (p : Coeff n) (x : ℝ) := ∑ i, p i * x ^ (i : ℕ)
def polyVec {n : ℕ} (p : Coeff n) : Poly := ∑ i : Fin (n+1), C (p i) * X ^ (i : ℕ)
lemma eval_polyVec {n : ℕ} (p : Coeff n) (x : ℝ) : (polyVec p).eval x = scalarEvalVec p x := by
  unfold polyVec scalarEvalVec
  exact map_sum (evalRingHom x) _ _ |>.trans (by simp)

def signReflect {n : ℕ} (p : Coeff n) : Coeff n := fun i => -(p i * (-1 : ℝ) ^ (i : ℕ))
lemma eval_signReflect {n : ℕ} (p : Coeff n) (x : ℝ) :
    scalarEvalVec (signReflect p) x = -scalarEvalVec p (-x) := by
  unfold scalarEvalVec signReflect
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [show -x = (-1 : ℝ)*x by ring,mul_pow]
  ring

def pointErr {n : ℕ} (p : Coeff n) (x : ℝ) : ℝ :=
  max |scalarEvalVec p x - 1| |scalarEvalVec p (-x) + 1|

def profile {n : ℕ} (δ : Gap) (p : Coeff n) : ℝ :=
  sSup (pointErr p '' Icc δ.val 1)

lemma eval_bound {n : ℕ} (p : Coeff n) {x : ℝ} (hx : |x| ≤ 1) :
    |scalarEvalVec p x| ≤ ∑ i, |p i| := by
  unfold scalarEvalVec
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul,abs_pow]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hx)

lemma pointErr_bound {n : ℕ} (p : Coeff n) {x : ℝ} (hx : |x| ≤ 1) :
    pointErr p x ≤ (∑ i, |p i|) + 1 := by
  unfold pointErr
  apply max_le
  · calc
      |scalarEvalVec p x - 1| ≤ |scalarEvalVec p x| + |(1:ℝ)| := abs_sub _ _
      _ ≤ _ := by simp; linarith [eval_bound p hx]
  · calc
      |scalarEvalVec p (-x) + 1| ≤ |scalarEvalVec p (-x)| + |(1:ℝ)| := abs_add_le _ _
      _ ≤ _ := by simp; linarith [eval_bound p (x := -x) (by simpa using hx)]

lemma band_abs {δ : Gap} {x : ℝ} (hx : x ∈ Icc δ.val 1) : |x| ≤ 1 := by
  rw [abs_of_nonneg (le_trans δ.property.1.le hx.1)]
  exact hx.2

lemma profile_nonempty {n : ℕ} (δ : Gap) (p : Coeff n) :
    (pointErr p '' Icc δ.val 1).Nonempty :=
  ⟨_,mem_image_of_mem _ ⟨le_of_lt δ.property.2,le_rfl⟩⟩

lemma profile_bdd {n : ℕ} (δ : Gap) (p : Coeff n) :
    BddAbove (pointErr p '' Icc δ.val 1) :=
  ⟨_, by rintro _ ⟨x,hx,rfl⟩; exact pointErr_bound p (band_abs hx)⟩

lemma pointErr_le_profile {n : ℕ} (δ : Gap) (p : Coeff n) {x : ℝ} (hx : x ∈ Icc δ.val 1) :
    pointErr p x ≤ profile δ p := le_csSup (profile_bdd δ p) (mem_image_of_mem _ hx)

lemma profile_nonneg {n : ℕ} (δ : Gap) (p : Coeff n) : 0 ≤ profile δ p :=
  (le_max_left _ _).trans' (abs_nonneg _ ) |>.trans (pointErr_le_profile δ p (x := 1) ⟨δ.property.2.le,le_rfl⟩)

theorem profile_Fits_iff {n : ℕ} (δ : Gap) (p : Coeff n) (ε : ℝ) :
    Fits (polyVec p) δ.val ε ↔ profile δ p ≤ ε := by
  constructor
  · intro h
    apply csSup_le (profile_nonempty δ p)
    rintro _ ⟨x,hx,rfl⟩
    simpa [pointErr,← eval_polyVec] using max_le (h.2 x hx).1 (h.2 x hx).2
  · intro h
    refine ⟨(profile_nonneg δ p).trans h,fun x hx => ?_⟩
    have hh := (pointErr_le_profile δ p hx).trans h
    simpa [pointErr,← eval_polyVec,max_le_iff] using hh

lemma profile_reflect {n : ℕ} (δ : Gap) (p : Coeff n) :
    profile δ (signReflect p) = profile δ p := by
  have he : pointErr (signReflect p) = pointErr p := by
    funext x
    unfold pointErr
    rw [eval_signReflect,eval_signReflect,neg_neg]
    rw [show -scalarEvalVec p (-x)-1 = -(scalarEvalVec p (-x)+1) by ring,
        show -scalarEvalVec p x+1 = -(scalarEvalVec p x-1) by ring,abs_neg,abs_neg,max_comm]
  simp [profile,he]

lemma scalarEvalVec_diff_bound {n : ℕ} (p q : Coeff n) {x : ℝ} (hx : |x| ≤ 1) :
    |scalarEvalVec p x - scalarEvalVec q x| ≤ (n+1 : ℝ) * dist p q := by
  have he : scalarEvalVec p x - scalarEvalVec q x = scalarEvalVec (p-q) x := by
    unfold scalarEvalVec
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.sub_apply]
    ring
  rw [he]
  apply (eval_bound (p-q) hx).trans
  calc
    ∑ i : Fin (n+1), |(p-q) i| ≤ ∑ _i : Fin (n+1), dist p q := by
      apply Finset.sum_le_sum
      intro i _
      simpa [Real.dist_eq] using dist_le_pi_dist p q i
    _ = _ := by simp

lemma pointErr_le_other {n : ℕ} (p q : Coeff n) {x : ℝ} (hx : |x| ≤ 1) :
    pointErr p x ≤ pointErr q x + (n+1 : ℝ)*dist p q := by
  unfold pointErr
  apply max_le
  · have hb := scalarEvalVec_diff_bound p q hx
    calc
      |scalarEvalVec p x - 1| = |(scalarEvalVec q x - 1)+(scalarEvalVec p x-scalarEvalVec q x)| := by ring_nf
      _ ≤ |scalarEvalVec q x - 1| + |scalarEvalVec p x-scalarEvalVec q x| := abs_add_le _ _
      _ ≤ _ := add_le_add (le_max_left _ _) hb
  · have hb := scalarEvalVec_diff_bound p q (x := -x) (by simpa using hx)
    calc
      |scalarEvalVec p (-x) + 1| = |(scalarEvalVec q (-x) + 1)+(scalarEvalVec p (-x)-scalarEvalVec q (-x))| := by ring_nf
      _ ≤ |scalarEvalVec q (-x) + 1| + |scalarEvalVec p (-x)-scalarEvalVec q (-x)| := abs_add_le _ _
      _ ≤ _ := add_le_add (le_max_right _ _) hb

theorem profile_lipschitz {n : ℕ} (δ : Gap) (p q : Coeff n) :
    |profile δ p - profile δ q| ≤ (n+1 : ℝ)*dist p q := by
  have h (a b : Coeff n) : profile δ a ≤ profile δ b + (n+1 : ℝ)*dist a b := by
    apply csSup_le (profile_nonempty δ a)
    rintro _ ⟨x,hx,rfl⟩
    exact (pointErr_le_other a b (band_abs hx)).trans (add_le_add_left (pointErr_le_profile δ b hx) _)
  have h1 := h p q
  have h2 := h q p
  rw [dist_comm q p] at h2
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma profile_uniform {n : ℕ} :
    ∀ η : ℝ, 0 < η → ∃ r > 0, ∀ p q : Coeff n,
      dist p q < r → ∀ δ : Gap, |profile δ p - profile δ q| < η := by
  intro η hη
  have hn : 0 < (n+1:ℝ) := by positivity
  refine ⟨η/(n+1),div_pos hη hn,fun p q h δ => (profile_lipschitz δ p q).trans_lt ?_⟩
  simpa [mul_comm] using (lt_div_iff₀ hn).mp h

variable {P : Type*} [TopologicalSpace P]
/-- The raw coefficient map must have exactly the original feasible range. -/
theorem raw_inf_eq_E {m : ℕ} (f : P → Coeff (2^m))
    (hraw : ∀ p : Poly, Feasible m p ↔ ∃ x : P, polyVec (f x) = p) (δ : Gap) :
    sInf (range fun x => profile δ (f x)) = E m δ.val := by
  let A := range fun x => profile δ (f x)
  have hne : A.Nonempty := by
    obtain ⟨x,_⟩ := (hraw 0).mp (feasible_zero m)
    exact ⟨_,⟨x,rfl⟩⟩
  have hb : BddBelow A := ⟨0,by rintro _ ⟨x,rfl⟩; exact profile_nonneg δ (f x)⟩
  apply le_antisymm
  · apply le_E
    intro p hp ε hfit
    obtain ⟨x,rfl⟩ := (hraw p).mp hp
    exact (csInf_le hb ⟨x,rfl⟩).trans ((profile_Fits_iff δ _ _).mp hfit)
  · apply le_csInf hne
    rintro _ ⟨x,rfl⟩
    exact E_le ((hraw _).mpr ⟨x,rfl⟩) ((profile_Fits_iff δ _ _).mpr le_rfl)

/-- Exact component consumer of GENERAL (1),(2), with the cell geometry and
raw compiler range bridge explicit. The profile quantifies all gaps after
choosing a single raw weight. -/
theorem general_component_consumer {m : ℕ} {ι : Type*} [Finite ι]
    (f : P → Coeff (2^m)) (G : ι → Set P)
    (B : Bool → Set (Coeff (2^m))) (sgn : ι → Bool)
    (hc : ∀ i, IsConnected (G i)) (ho : ∀ i, IsOpen (G i))
    (hd : Dense (⋃ i, G i)) (hG : (⋃ i,G i) ⊆ robustLocus f)
    (hL : outputClosure f = B false ∪ B true)
    (hcl : ∀ i, closure (f '' G i) = B (sgn i))
    (hsym : ∀ b p, p ∈ B b → signReflect p ∈ B (!b))
    (hraw : ∀ p : Poly, Feasible m p ↔ ∃ x : P, polyVec (f x) = p)
    {S : Set P} (hS : S = robustLocus f ∨ S = maximalLocus f ∨ S = openLocus f)
    {x : P} (hx : x ∈ S) :
    ∃ i, IsOpen (G i) ∧ G i ⊆ connectedComponentIn S x ∧
      (∀ p ∈ outputClosure f, ∀ η > 0, ∃ θ ∈ G i, ∀ δ : Gap,
        |profile δ (f θ) - profile δ p| < η) ∧
      (∀ δ : Gap, sInf ((fun θ => profile δ (f θ)) '' connectedComponentIn S x) = E m δ.val) := by
  have hGS : (⋃ i,G i) ⊆ S := by
    rcases hS with rfl|rfl|rfl
    · exact hG
    · exact hG.trans (robust_subset_maximal f)
    · exact hG.trans (robust_subset_open f)
  obtain ⟨i,hi⟩ := component_contains_cell G hc hd hGS hx
  have happ := cell_uniform_profile G f B sgn signReflect profile hL hcl hsym profile_reflect profile_uniform i
  refine ⟨i,ho i,hi,happ,fun δ => ?_⟩
  rw [← raw_inf_eq_E f hraw]
  exact component_infimum f profile profile_nonneg ⟨x,mem_connectedComponentIn hx⟩
    (fun p hp η hη => by obtain ⟨θ,hθ,he⟩ := happ p hp η hη; exact ⟨θ,hi hθ,he⟩) δ

end
end MF01.General
