module

public import StructureCompetition.IsolatedGaps.Coordinates

/-! Openness, semialgebraicity and positive distance in the normalized ambient chart. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module RealProjection SemiGeometry Set
open scoped Polynomial
noncomputable section

def exactImage (l : Level) (c : ℝ) : Set (Space l) :=
  {x | InImage l c (encode l 1 x)}

def singleImage (l : Level) (σ : Side) (c : ℝ) : Set (Space l) :=
  {x | Hit l σ c (encode l 1 x)}

def test (l : Level) (σ : Side) (c : ℝ) (x : Space l) :=
  margin l σ c (encode l 1 x) x.1 (fifth l x)

variable (l : Level) (σ : Side) (c : ℝ)

theorem test_polynomial : IsPoly (test l σ c) :=
  margin_poly l σ (.const c) (encode_rows l 1) PMap.fst.scalar (fifth_poly l)

theorem single_test (x : Space l) : x ∈ singleImage l σ c ↔ test l σ c x ≤ 0 := by
  rw [singleImage,mem_ofPred_eq,hit_iff (encode_head l 1 x),test,margin,sub_nonpos]

theorem image_union : exactImage l c = singleImage l .plus c ∪ singleImage l .minus c := by
  ext x
  have hh := image_test (encode_head l 1 x) c
  change InImage l c (encode l 1 x) ↔ Hit l .plus c (encode l 1 x) ∨ Hit l .minus c (encode l 1 x)
  unfold Miss at hh
  tauto

theorem closed_single : IsClosed (singleImage l σ c) := by
  rw [show singleImage l σ c = {x | test l σ c x ≤ 0} from Set.ext (single_test l σ c)]
  exact isClosed_le (poly_continuous (test_polynomial ..)) continuous_const

theorem closed_exact : IsClosed (exactImage l c) := by
  rw [image_union]
  exact (closed_single ..).union (closed_single ..)

theorem single_semi : Semi (fun x => x ∈ singleImage l σ c) :=
  ((test_polynomial l σ c).le (.const 0)).congr fun x => (single_test l σ c x).symm

theorem image_semi : Semi (fun x => x ∈ exactImage l c) := by
  rw [image_union]
  exact (single_semi ..).or (single_semi ..)

theorem single_not_dense : ¬Dense (singleImage l σ c) := by
  obtain ⟨Y,z,g,hy,hn⟩ := single_miss l σ c
  intro hd
  have hx := hd (decode l Y)
  rw [(closed_single ..).closure_eq,singleImage,mem_ofPred_eq,hy.encode_decode] at hx
  exact hn hx

theorem gap_iff : (exactImage l c)ᶜ.Nonempty ↔ |displacement l c| < 1/2 := by
  rw [← prescribed_gap]
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨_,_,_,encode_head l 1 x,hx⟩
  rintro ⟨Y,z,g,hy,hn⟩
  exact ⟨decode l Y,by simpa only [exactImage,mem_compl_iff,mem_ofPred_eq,hy.encode_decode] using hn⟩

theorem ball_gap : (∃ x : Space l, ∃ ε : ℝ, 0 < ε ∧ Metric.ball x ε ⊆ (exactImage l c)ᶜ) ↔
    |displacement l c| < 1/2 := by
  rw [← gap_iff]
  constructor
  · rintro ⟨x,ε,hε,h⟩
    exact ⟨x,h (Metric.mem_ball_self hε)⟩
  rintro ⟨x,hx⟩
  exact ⟨x,Metric.isOpen_iff.mp (closed_exact l c).isOpen_compl x hx⟩

theorem closed_coverage : closure (exactImage l c) = univ ↔ 1/2 ≤ |displacement l c| := by
  rw [(closed_exact ..).closure_eq,← not_lt,← gap_iff]
  constructor
  · intro he
    rw [he]
    simp
  intro h
  exact Set.eq_univ_of_forall fun x => Classical.byContradiction fun hn => h ⟨x,hn⟩

end

end StructureCompetition.IsolatedGaps
