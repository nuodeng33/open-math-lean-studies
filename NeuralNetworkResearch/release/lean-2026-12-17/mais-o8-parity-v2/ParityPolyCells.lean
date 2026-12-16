import ParityPolyCost

/-! Genuine survivor areas and transfer on each partition piece.
The empty or lower-dimensional cell cases use the same identities. -/
noncomputable section
namespace MAIS.CoinLine.Parity.PolySize
open MeasureTheory Set Filter Finset Metric Real
open scoped ENNReal Classical Topology

variable {ι : Type} [Fintype ι] {S : System ι} {H : Bounds S}

def selected (S : System ι) (i : ι) (A : Set Point) := S.cell i ∩ S.F i ⁻¹' A
def back (S : System ι) (A : Set Point) := ⋃ i, selected S i A
def finite (S : System ι) : ℕ → Set Point
  | 0 => S.box
  | n+1 => back S (finite S n)
def forever (S : System ι) := ⋂ n, finite S n
def area (S : System ι) (n : ℕ) := volume.real (finite S n)
def survivor (S : System ι) := volume.real (forever S)

variable {A : Set Point}

theorem selected_closed (S : System ι) (i : ι) (ha : IsClosed A) :
    IsClosed (selected S i A) :=
  (S.smooth i).preimage_isClosed_of_isClosed (S.closed i) ha

theorem back_sub (S : System ι) (A : Set Point) : back S A ⊆ S.box := by
  intro x hx
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
  exact S.inside i hi.1

theorem back_closed (S : System ι) (ha : IsClosed A) : IsClosed (back S A) :=
  isClosed_iUnion_of_finite (fun i => selected_closed S i ha)

theorem finite_sub (S : System ι) : ∀ n, finite S n ⊆ S.box
  | 0 => Subset.rfl
  | _+1 => back_sub S _

theorem finite_compact (S : System ι) : ∀ n, IsCompact (finite S n)
  | 0 => S.compact
  | n+1 => S.compact.of_isClosed_subset (back_closed S (finite_compact S n).isClosed)
       (back_sub S _)

theorem nested (S : System ι) : Antitone (finite S) := by
  apply antitone_nat_of_succ_le
  intro n
  induction n with
  | zero => exact back_sub S _
  | succ n ih =>
    apply Set.iUnion_mono
    intro i x hx
    exact ⟨hx.1, ih hx.2⟩

theorem survivor_le (S : System ι) (n : ℕ) : survivor S ≤ area S n :=
  measureReal_mono (Set.iInter_subset (finite S) n) (finite_compact S n).measure_lt_top.ne

theorem area_limit (S : System ι) : Tendsto (area S) atTop (𝓝 (survivor S)) := by
  have h : IsCompact (forever S) := S.compact.of_isClosed_subset
    (isClosed_iInter fun n => (finite_compact S n).isClosed) (iInter_subset (finite S) 0)
  have ht := tendsto_measure_iInter_atTop (μ:=volume)
    (fun n => (finite_compact S n).measurableSet.nullMeasurableSet)
    (nested S) ⟨0,(finite_compact S 0).measure_lt_top.ne⟩
  exact (ENNReal.tendsto_toReal h.measure_lt_top.ne).comp ht

variable (P : Piece H)

def charge (A : Set Point) := ∫ x in P.face ∩ A, P.f x

theorem charge_cap (ha : IsCompact A) :
    charge P A ≤ cost P * √(volume.real A) := by
  have hc := P.compact.inter_right ha.isClosed
  have hi : IntegrableOn (fun _ : Point => peak P) (P.face ∩ A) volume :=
    integrableOn_const hc.measure_lt_top.ne
  have hx := setIntegral_mono_on ((total_integrable P).mono_set inter_subset_left) hi
    hc.measurableSet (fun _ hx => peak_ge P hx.1)
  rw [setIntegral_const,smul_eq_mul,mul_comm] at hx
  rw [cost,mul_assoc]
  exact hx.trans (mul_le_mul_of_nonneg_left (survive_width P.compact ha) (peak_nn P))

theorem change_piece (i : ι) (ha : IsClosed A) :
    charge P (selected S i A) = charge (step P i) A := by
  let Z := pieceImage P i ∩ A
  have hm : MeasurableSet Z := ((compact_image P i).inter_right ha).measurableSet
  have hs : Z ⊆ S.F i '' S.cell i := fun _ h => image_sub P i h.1
  have he : S.G i '' Z = P.face ∩ selected S i A := by
    ext x;constructor
    · rintro ⟨_,⟨⟨y,hy,rfl⟩,ha⟩,rfl⟩
      rw [S.undo i hy.2]
      exact ⟨hy.1,hy.2,ha⟩
    · intro hx
      exact ⟨S.F i x,⟨mem_image_of_mem _ ⟨hx.1,hx.2.1⟩,hx.2.2⟩,S.undo i hx.2.1⟩
  have hinj : InjOn (S.G i) Z := by
    rintro _ ⟨⟨x,hx,rfl⟩,_⟩ _ ⟨⟨y,hy,rfl⟩,_⟩ he
    rw [S.undo i hx.2,S.undo i hy.2] at he
    exact congrArg _ he
  haveI : Measure.IsAddHaarMeasure (volume : Measure Point) := by rw [Measure.volume_eq_prod];infer_instance
  unfold charge
  rw [←he, integral_image_eq_integral_abs_det_fderiv_smul volume hm
    (fun x hx => (S.deriv i x (hs hx)).hasFDerivWithinAt) hinj]
  apply setIntegral_congr_fun hm
  intro x hx
  change |(S.D i x).det| • P.f (S.G i x) = S.J i x * P.f (S.G i x)
  rw [S.jac i x (hs hx),smul_eq_mul]

end MAIS.CoinLine.Parity.PolySize
