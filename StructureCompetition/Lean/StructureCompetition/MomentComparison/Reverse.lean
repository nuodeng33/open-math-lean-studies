module

public import StructureCompetition.MomentComparison.Transport

/-! Extract a reverse spectral certificate at a receiving direction without equality. -/
@[expose] public section
namespace StructureCompetition.MomentComparison
open Filter Topology Metric
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma select_term {n : ℕ} {cost test : Fin n → ℝ} {C δ : ℝ}
    (hc : ∀ i, 0 ≤ cost i) (hd : 0 < δ) (hC : 0 < C) (h : ∑ i, cost i ≤ C)
    (ht : ∑ i, test i ≤ -(δ*C)) :
    ∃ i, test i < 0 ∧ test i ≤ -(δ*cost i) := by
  obtain ⟨i,hi⟩ : ∃ i, test i < 0 := by
    by_contra! h'
    exact (ht.trans_lt (neg_neg_of_pos (mul_pos hd hC))).not_ge (Finset.sum_nonneg fun i _ => h' i)
  by_contra! bad
  have hle (j) (_ : j ∈ Finset.univ) : -(δ*cost j) ≤ test j := by
    rcases lt_or_ge (test j) 0 with e|e
    · exact (bad j e).le
    exact (neg_nonpos.mpr (mul_nonneg hd.le (hc j))).trans e
  have hl := Finset.sum_lt_sum hle ⟨i,Finset.mem_univ _,bad i hi⟩
  rw [Finset.sum_neg_distrib,← Finset.mul_sum] at hl
  exact hl.not_ge (ht.trans (neg_le_neg (mul_le_mul_of_nonneg_left h hd.le)))

variable [FiniteDimensional ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

variable {K : Cone E} {L : Cone F} {A : Set (Sym E →ₗ[ℝ] Sym F)}
variable {C δ : ℝ} {p : F} {Q : Op F}

/-- The input direction belongs to the least eigenspace of the selected pullback. -/
def Reveals (K : Cone E) (A : Set (Sym E →ₗ[ℝ] Sym F)) (Q : Op F) (δ : ℝ) :=
  ∃ Φ ∈ A, 0 < mass Φ ∧ δ ≤ -least (pull Φ Q : Op E) / mass Φ ∧
    ∃ x : E, ‖x‖ = 1 ∧ (pull Φ Q : Op E) x = least (pull Φ Q : Op E) • x ∧
      δ/(1+δ) ≤ K.miss x ^ 2

lemma reveals_of_piece {Φ : Sym E →ₗ[ℝ] Sym F} {Z : Sym E}
    (ha : Φ ∈ A) (h : Preserves K L Φ) (hz : PSD Z) (hq : PositiveOn L Q)
    (hn : ‖Q‖ ≤ 1) (hd : 0 < δ) (ht : observe Q (Φ Z) < 0)
    (hs : observe Q (Φ Z) ≤ -(δ*(mass Φ * tr Z))) :
    Reveals K A Q δ := by
  have hc : 0 < mass Φ * tr Z := by
    have hc' := (observe_unit hn (Φ Z)).trans (nuclear_map Φ Z)
    rw [hz.nuclear_eq] at hc'
    exact (abs_pos.mpr ht.ne).trans_le hc'
  have hm := (mass_nonneg Φ).lt_of_ne (Ne.symm (left_ne_zero_of_mul hc.ne'))
  have hz' := hz.trace.lt_of_ne (Ne.symm (right_ne_zero_of_mul hc.ne'))
  let M : Op E := pull Φ Q
  have hlow : least M * tr Z ≤ observe M Z := hz.lower (fun z => (spectral_bounds M z).1)
  have he : least M ≤ -(δ*mass Φ) := by
    rw [← observe_pull,← mul_assoc,← neg_mul] at hs
    exact le_of_mul_le_mul_right (hlow.trans hs) hz'
  refine ⟨Φ,ha,hm,(le_div_iff₀ hm).mpr (by rw [le_neg]; exact he),?_⟩
  have hZ : Z ≠ 0 := by intro h0; rw [h0,map_zero] at hz'; exact lt_irrefl _ hz'
  have hntr : Nontrivial E := by
    rcases subsingleton_or_nontrivial E with ht'|ht'
    · exact (hZ (Subtype.ext (by ext y; exact Subsingleton.elim _ _))).elim
    exact ht'
  obtain ⟨x,hx,heq⟩ := least_attained M
  have hme := eigen_least (Sym.self (pull Φ Q)) hx heq
  refine ⟨x,hx,hme,?_⟩
  obtain ⟨u,hu⟩ := K.nearest hx
  have hp := Cone.point_bound (Sym.self _).isSymmetric (h.pull_positive hq)
    (pull_upper Φ hn) hx hme hu
  have hh : 0 ≤ 1-K.miss x^2 := by nlinarith [hu.2.2,sq_nonneg ⟪x,u⟫]
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hm
  change 0 ≤ least M * (1-K.miss x^2) + mass Φ*K.miss x^2 at hp
  nlinarith only [hp,mul_le_mul_of_nonneg_right he hh]

theorem reveals_of_sum {Y : Sym F} (h : Admissible K L A) (hp : PositiveOn L Q)
    (hn : ‖Q‖ ≤ 1) (hC : 0 < C) (hd : 0 < δ)
    (hy : Y ∈ within A C) (he : observe Q Y ≤ -(δ*C)) : Reveals K A Q δ := by
  obtain ⟨n,Φ,Z,ha,hz,hc,rfl⟩ := hy
  rw [map_sum] at he
  obtain ⟨i,hi,hs⟩ := select_term (cost := fun j => mass (Φ j) * tr (Z j))
    (fun j => mul_nonneg (mass_nonneg _) (hz j).trace) hd hC hc he
  exact reveals_of_piece (ha i) (h _ (ha i)) (hz i) hp hn hd hi hs

theorem reveals_exact (h : Admissible K L A) (hp : ‖p‖ = 1) (hw : L.miss p = L.error)
    (hl : L.error^2 ≤ 1/2) (hpos : 0 < L.error) (hC : 0 < C) (hy : atom p ∈ within A C) :
    Reveals K A (L.candidate p) (L.ratio/C) := by
  have hr : 0 < L.ratio := div_pos (by positivity) L.denominator_pos
  exact reveals_of_sum h (L.candidate_dual hp hw).2.1 (L.candidate_norm hp hw hl)
    hC (div_pos hr hC) hy (by rw [observe_atom,L.candidate_value hp,div_mul_cancel₀ _ hC.ne'])

theorem reveals_closure (h : Admissible K L A) (hp : ‖p‖ = 1) (hw : L.miss p = L.error)
    (hl : L.error^2 ≤ 1/2) (hC : 0 < C) (hy : atom p ∈ closure (within A C))
    (hd : 0 < δ) (hd' : δ < L.ratio / C) :
    Reveals K A (L.candidate p) δ := by
  have ho : IsOpen {Y | observe (L.candidate p) Y < -(δ*C)} :=
    isOpen_lt (observe (L.candidate p)).continuous_of_finiteDimensional continuous_const
  have hlt : observe (L.candidate p) (atom p) < -(δ*C) := by
    rw [observe_atom,L.candidate_value hp,neg_lt_neg_iff]
    exact (lt_div_iff₀ hC).mp hd'
  obtain ⟨Y,hY,hy'⟩ := mem_closure_iff.mp hy _ ho hlt
  exact reveals_of_sum h (L.candidate_dual hp hw).2.1 (L.candidate_norm hp hw hl)
    hC hd hy' (le_of_lt hY)

theorem reverse_distance (h : Admissible K L A) (hp : ‖p‖ = 1) (hw : L.miss p = L.error)
    (hl : L.error^2 ≤ 1/2) (hpos : 0 < L.error) (hy : atom p ∈ within A C) :
    ∃ Φ ∈ A, 0 < mass Φ ∧ L.ratio/C ≤ -least (pull Φ (L.candidate p) : Op E) / mass Φ ∧
      ∃ x : E, ‖x‖ = 1 ∧ L.ratio/(C+L.ratio) ≤ K.miss x ^ 2 := by
  have hC : 0 < C := by
    by_contra! hn
    have hh := (comparison h hp hw (subset_closure hy)).1
    exact (sq_pos_of_pos hpos).not_ge (hh.trans (mul_nonpos_of_nonpos_of_nonneg hn K.ratio_nonneg))
  obtain ⟨Φ,ha,hm,hr,x,hx,_,hd⟩ := reveals_exact h hp hw hl hpos hC hy
  refine ⟨Φ,ha,hm,hr,x,hx,?_⟩
  have hh : 0 < C+L.ratio := add_pos_of_pos_of_nonneg hC L.ratio_nonneg
  have hv : 0 < 1+L.ratio/C := add_pos_of_pos_of_nonneg one_pos (div_nonneg L.ratio_nonneg hC.le)
  convert hd using 1
  field_simp

end

end StructureCompetition.MomentComparison
