import MirrorVolume

noncomputable section
namespace ProjectSign
variable {K G M : Type} [Field K] [CharZero K] [Group G] [Fintype G] [Monoid M]

variable {ι : Type} [DecidableEq ι] [Fintype ι]

def projector (ι K : Type) [DecidableEq ι] [Fintype ι] [Field K] :
    Module.End K (Table ι K) := avg (signedChar K ι) (tableAct K ι)

theorem fixesVolume :
    projector ι K (vol ι K) = vol ι K :=
  fixed signedSquare ((tableCondition _).mpr volIdent)

theorem volumeNotZero : vol ι K ≠ 0 := by
  intro e
  have hh := valueId (ι := ι) (K := K)
  rw [e] at hh
  exact zero_ne_one hh

theorem projectsToLine (v : Table ι K) :
    v ∈ LinearMap.range (projector ι K) ↔ ∃ c : K, v = c • vol ι K := by
  constructor
  · intro h
    have ht := (range_iff signedSquare (r := tableAct K ι) v).mp h
    exact ⟨v id,scalarOnly ((tableCondition v).mp ht)⟩
  · rintro ⟨c,rfl⟩
    exact ⟨c • vol ι K, by rw [map_smul,fixesVolume]⟩

theorem coefficient (v : Table ι K) :
    projector ι K v = projector ι K v id • vol ι K :=
  scalarOnly ((tableCondition _).mp (eigen signedSquare (tableAct K ι) v))

theorem spanFromOne (A : Submodule K (Table ι K)) :
    vol ι K ∈ A ↔ ∃ v : Table ι K, v ∈ A ∧
      v ∈ LinearMap.range (projector ι K) ∧ v ≠ 0 := by
  constructor
  · intro h
    exact ⟨_,h,⟨_,fixesVolume⟩,volumeNotZero⟩
  · rintro ⟨v,hv,hr,hn⟩
    obtain ⟨c,rfl⟩ := (projectsToLine v).mp hr
    have hc : c ≠ 0 := fun h => hn (by rw [h,zero_smul])
    simpa only [inv_smul_smul₀ hc] using A.smul_mem c⁻¹ hv

theorem spanFromProjection (A : Submodule K (Table ι K))
    (ha : ∀ v ∈ A, projector ι K v ∈ A) :
    vol ι K ∈ A ↔ ∃ v ∈ A, projector ι K v id ≠ 0 := by
  constructor
  · intro h
    exact ⟨_,h,by rw [fixesVolume,valueId]; exact one_ne_zero⟩
  · rintro ⟨v,hv,hn⟩
    apply (spanFromOne A).mpr
    exact ⟨_,ha _ hv,⟨v,rfl⟩,fun e => hn (by rw [e]; rfl)⟩


end ProjectSign
