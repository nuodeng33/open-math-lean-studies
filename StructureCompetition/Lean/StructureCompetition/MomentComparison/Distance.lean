module

public import StructureCompetition.MomentComparison.Distribution

/-! Unrestricted nuclear distance from a density matrix to the reachable moment cone. -/
@[expose] public section
namespace StructureCompetition.MomentComparison
open Filter Topology Metric
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E]

lemma mix_mem {ι : Type*} [Fintype ι] {w : ι → ℝ} {Z : ι → Sym E} {K : Cone E}
    (hw : ∀ i, 0 ≤ w i) (hz : ∀ i, Z i ∈ K.moments) :
    ∑ i, w i • Z i ∈ K.moments := Conic.sum _ fun i _ => K.moments_scale (hz i) (hw i)

lemma mix_psd {ι : Type*} [Fintype ι] {w : ι → ℝ} {Z : ι → Sym E}
    (hw : ∀ i, 0 ≤ w i) (hz : ∀ i, PSD (Z i)) : PSD (∑ i, w i • Z i) := by
  intro x
  rw [quad_sum]
  exact Finset.sum_nonneg fun i _ => by
    change 0 ≤ quad (w i • (Z i : Op E)) x
    rw [quad_scale]
    exact mul_nonneg (hw i) (hz i _)

namespace Cone

variable (K : Cone E) {p : E} {A Z : Sym E}

def distance (A : Sym E) : ℝ := sInf ((fun Z => nuclear (Z-A)) '' K.moments)

lemma distance_le (hz : Z ∈ K.moments) (A : Sym E) : K.distance A ≤ nuclear (Z-A) := by
  unfold distance
  refine csInf_le ?_ ⟨Z,hz,rfl⟩
  exact ⟨0,by rintro _ ⟨Y,_,rfl⟩; exact nuclear_nonneg _⟩

lemma le_distance {c : ℝ} (h : ∀ Z ∈ K.moments, c ≤ nuclear (Z-A)) : c ≤ K.distance A := by
  refine le_csInf (Set.Nonempty.image _ ⟨_,K.moments_zero⟩) ?_
  rintro _ ⟨Z,hz,rfl⟩
  exact h Z hz

lemma distance_nonneg (A : Sym E) : 0 ≤ K.distance A :=
  K.le_distance (fun _ _ => nuclear_nonneg _)

lemma testing_distance {Q : Op E} (hq : PositiveOn K Q) (hn : ‖Q‖ ≤ 1) (A : Sym E) :
    -observe Q A ≤ K.distance A := by
  apply K.le_distance
  intro Z hz
  have h := (le_abs_self _).trans (observe_unit hn (Z-A))
  rw [map_sub] at h
  linarith [K.positive_iff.mp hq Z hz]

lemma lower_at_worst (hp : ‖p‖ = 1) (hw : K.miss p = K.error) (hs : K.error^2 ≤ 1/2) :
    K.ratio ≤ K.distance (atom p) := by
  have h := K.testing_distance (K.candidate_dual hp hw).2.1 (K.candidate_norm hp hw hs) (atom p)
  rwa [observe_atom,K.candidate_value hp,neg_neg] at h

variable [Nontrivial E]

theorem cover_density (hz : PSD A) (ht : tr A = 1) :
    ∃ Z ∈ K.moments, PSD (Z-A) ∧ tr Z ≤ 1 + K.ratio := by
  choose Y hy hd he using (fun i => (K.best_noise ((axis A).norm_eq_one i)).1)
  have hv := PSD.iff.mp hz
  refine ⟨_,mix_mem hv hy,?_,?_⟩
  · have h := mix_psd hv hd
    simp only [smul_sub,Finset.sum_sub_distrib] at h
    have hs : ∑ i, value A i • atom (axis A i) = A := spectral A
    rwa [hs] at h
  · rw [map_sum]
    simp only [map_smul,smul_eq_mul,he]
    have hu : ∑ i, value A i = 1 := (tr_spectral A).symm.trans ht
    calc
      _ ≤ ∑ i, value A i * (1+K.ratio) :=
        Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (K.gauge_sq_le ((axis A).norm_eq_one i)) (hv i)
      _ = _ := by rw [← Finset.sum_mul,hu,one_mul]

theorem distance_bound_density (hz : PSD A) (ht : tr A = 1) : K.distance A ≤ K.ratio := by
  obtain ⟨Z,hz,hd,he⟩ := K.cover_density hz ht
  refine (K.distance_le hz A).trans ?_
  rw [hd.nuclear_eq,map_sub,ht]
  linarith

theorem distance_maxima (hs : K.error^2 ≤ 1/2) :
    IsGreatest {t | ∃ x : E, ‖x‖ = 1 ∧ K.distance (atom x) = t} K.ratio ∧
    IsGreatest {t | ∃ Z : Sym E, PSD Z ∧ tr Z = 1 ∧ K.distance Z = t} K.ratio := by
  obtain ⟨p,hp,hw⟩ := K.worst
  have trp : tr (atom p) = 1 := by rw [tr_atom,hp,one_pow]
  have he := le_antisymm (K.distance_bound_density (PSD.atom p) trp) (K.lower_at_worst hp hw hs)
  refine ⟨⟨⟨p,hp,he⟩,?_⟩,⟨⟨_,PSD.atom p,trp,he⟩,?_⟩⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact K.distance_bound_density (PSD.atom x) (by rw [tr_atom,hx,one_pow])
  · rintro _ ⟨Z,hz,ht,rfl⟩
    exact K.distance_bound_density hz ht

end Cone

end

end StructureCompetition.MomentComparison
