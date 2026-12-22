module

public import StructureCompetition.MomentComparison.TraceEquality

/-! Every term of an optimal decomposition transports all of its least directions and all their contacts. -/
@[expose] public section
namespace StructureCompetition.MomentComparison
open Filter Topology Metric
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

variable {K : Cone E} {L : Cone F} {Φ : Sym E →ₗ[ℝ] Sym F} {p : F} {x u : E}

lemma contact_image {Y : Sym F} (hp : ‖p‖ = 1) (hw : L.miss p = L.error)
    (h : observe (L.candidate p) Y = 0)
    {n : ℕ} {v : Fin n → F} {w : Fin n → ℝ} (hv : ∀ j, v j ∈ L.carrier)
    (hw' : ∀ j, 0 ≤ w j) (he : ∑ j, w j • atom (v j) = Y)
    (j : Fin n) (hj : w j ≠ 0) (hj' : v j ≠ 0) :
    L.Near p (NormedSpace.normalize (v j)) := by
  apply (Cone.candidate_zero_iff hw (show NormedSpace.normalize (v j) ∈ L.carrier from
    L.smul _ (hv j)) (NormedSpace.norm_normalize hj')).mp
  have hz := zero_images (L.candidate_dual hp hw).2.1 hv hw' (he.symm ▸ h) j hj
  rw [quad_normalize] at hz
  exact (mul_eq_zero.mp hz).resolve_left (by positivity)

lemma pull_upper {Q : Op F} (Φ : Sym E →ₗ[ℝ] Sym F) (hn : ‖Q‖ ≤ 1) :
    Upper (pull Φ Q : Op E) (mass Φ) :=
  fun z => (Upper.of_norm _ z).trans (mul_le_mul_of_nonneg_right (pull_norm _ hn) (sq_nonneg _))

def SendsContacts (K : Cone E) (L : Cone F) (Φ : Sym E →ₗ[ℝ] Sym F) (p : F) : Prop :=
  ∀ x, ‖x‖ = 1 → (pull Φ (L.candidate p) : Op E) x = -(K.ratio * mass Φ) • x →
    K.miss x = K.error ∧ ∀ u, K.Near x u →
      observe (L.candidate p) (Φ (atom u)) = 0 ∧
      ∀ (n : ℕ) (v : Fin n → F) (w : Fin n → ℝ),
        (∀ j, v j ∈ L.carrier) → (∀ j, 0 ≤ w j) →
        ∑ j, w j • atom (v j) = Φ (atom u) →
        ∀ j, w j ≠ 0 → v j ≠ 0 → L.Near p (NormedSpace.normalize (v j))

theorem sends_contacts (h : Preserves K L Φ) (hp : ‖p‖ = 1) (hw : L.miss p = L.error)
    (hl : L.error^2 ≤ 1/2) (hc : 0 < mass Φ) : SendsContacts K L Φ p := by
  intro x hx he
  have hpos := h.pull_positive (L.candidate_dual hp hw).2.1
  have hu := pull_upper Φ (L.candidate_norm hp hw hl)
  have ht := fun u (hn : K.Near x u) =>
    Cone.contact_bound (Sym.self _) hpos hu hc hx he hn
  obtain ⟨u,hn⟩ := K.nearest hx
  refine ⟨(ht _ hn).1,?_⟩
  intro v hv
  have hv' := (ht _ hv).2.1
  rw [quad_pull] at hv'
  exact ⟨hv',fun _ _ _ hz hw' he' => contact_image hp hw hv' hz hw' he'⟩

variable {n : ℕ} {maps : Fin n → Sym E →ₗ[ℝ] Sym F} {Z : Fin n → Sym E}

theorem term_equality (ha : ∀ i, Preserves K L (maps i)) (hz : ∀ i, PSD (Z i))
    (hp : ‖p‖ = 1) (hw : L.miss p = L.error) (hl : L.error^2 ≤ 1/2)
    (hs : ∑ i, maps i (Z i) = atom p)
    (he : L.ratio = (∑ i, mass (maps i) * tr (Z i)) * K.ratio) (i : Fin n) :
    -(K.ratio * mass (maps i)) * tr (Z i) = observe (pull (maps i) (L.candidate p)) (Z i) := by
  have hlow := fun j (_ : j ∈ Finset.univ) =>
    (ha j).lower (L.candidate_dual hp hw).2.1 (L.candidate_norm hp hw hl) (hz j)
  rw [observe_pull]
  refine ((Finset.sum_eq_sum_iff_of_le hlow).mp ?_) i (Finset.mem_univ i)
  rw [← map_sum,hs,observe_atom,L.candidate_value hp,he,Finset.sum_mul,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem transport_equality (ha : ∀ i, Preserves K L (maps i)) (hz : ∀ i, PSD (Z i))
    (hp : ‖p‖ = 1) (hw : L.miss p = L.error) (hl : L.error^2 ≤ 1/2)
    (hs : ∑ i, maps i (Z i) = atom p)
    (he : L.ratio = (∑ i, mass (maps i) * tr (Z i)) * K.ratio) (i : Fin n)
    (hc : mass (maps i) * tr (Z i) ≠ 0) :
    let Q : Op E := pull (maps i) (L.candidate p)
    least Q = -(K.ratio * mass (maps i)) ∧
    (∀ x, Q ((Z i : Op E) x) = -(K.ratio * mass (maps i)) • (Z i : Op E) x) ∧
    SendsContacts K L (maps i) p := by
  have hm : 0 < mass (maps i) := (mass_nonneg _).lt_of_ne (Ne.symm
    (left_ne_zero_of_mul hc))
  have ht : 0 < tr (Z i) := (hz i).trace.lt_of_ne (Ne.symm (right_ne_zero_of_mul hc))
  have hlow := Cone.lower_quad (Sym.self _) ((ha i).pull_positive (L.candidate_dual hp hw).2.1)
    hm.le (pull_upper _ (L.candidate_norm hp hw hl))
  have hx := term_equality ha hz hp hw hl hs he i
  exact ⟨(hz i).least_of_equality ht hlow hx, (hz i).range_eigen (Sym.self _) hlow hx,
    sends_contacts (ha i) hp hw hl hm⟩

end

end StructureCompetition.MomentComparison
