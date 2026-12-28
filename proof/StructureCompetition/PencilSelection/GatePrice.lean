module

public import StructureCompetition.PencilSelection.GapRows

/-!
# An upper bound for the cost of the new pivot column

SEVEN-FLAG.md §1. Either record both normalized inputs or
record only the free rows of the reduced output. The two special
skips are used solely on the indicated pivot sets and degrees.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def skipRows (D : Finset ℕ) (a b z : ℕ) : Finset ℕ :=
  if z=8 ∧ a=4 ∧ b=4 ∧ D=fourPivots then {7}
  else if z=12 ∧ a=8 ∧ b=8 ∧ D=eightPivots then {7,11} else ∅

def openRows (D : Finset ℕ) (a b z : ℕ) :=
  Finset.range z \ (D ∪ skipRows D a b z)

def gatePrice (D : Finset ℕ) (a b z : ℕ) : ℕ :=
  min ((lowInputs D a).card+(lowInputs D b).card) (openRows D a b z).card

variable {s : Finset ℝ} {V : Reg} {D : Finset ℕ} {e : ℕ → ℝ[X]}
  {p q w : ℝ[X]} {n a b z : ℕ}

theorem Recorded.twelve (hr : Recorded s eightPivots e)
    (h : GateRows V eightPivots e) (hv : Program initial n V)
    (hp : SameRow V 8 p) (hq : SameRow V 8 q)
    (he : w = reducedColumn eightPivots e (p*q))
    (hw : w.coeff 12 = 1) (h8 : w.coeff 8 = 0)
    (h10 : w.coeff 10 ∈ scalars s) (h9 : w.coeff 9 ∈ scalars s) :
    w.coeff 7 ∈ scalars s ∧ w.coeff 11 ∈ scalars s := by
  obtain ⟨L,hl,hz,hd⟩ := h.twelve_gap hv hp hq
  rw [← he] at hd
  have hh := h.column (by decide : 8 ∈ eightPivots)
  have ht : quarticSlope e ∈ scalars s := hr 4 (by decide) 3
  have hk := hr 8 (by decide)
  have hm := hk.mul (known_quartic hh hl hd hw hz ht hk h10 h9)
  have hc : (w-e 8*L).coeff 8 ∈ scalars s := by
    rw [coeff_sub,h8];exact (scalars s).sub_mem (scalars s).zero_mem (hm _)
  have hg : (w-e 8*L).coeff 7 ∈ scalars s := next_known hd ht hc
  have hu : w ∈ alignedRows 3 (quarticSlope e) := by
    have h₁ := aligned_mul (i := 2) (j := 1) (by decide) (by decide) (h.octic_align hv) hl
    simpa only [sub_add_cancel] using (alignedRows 3 _).add_mem
      (aligned_mono (by decide : 2 < 3) hd) h₁
  refine ⟨?_,next_known hu ht (by change w.coeff 12 ∈ _;rw [hw];exact (scalars s).one_mem)⟩
  simpa only [coeff_sub,sub_add_cancel] using (scalars s).add_mem hg (hm 7)

theorem Recorded.skipped (hr : Recorded s D e) (h : GateRows V D e)
    (hv : Program initial n V) (hp : SameRow V a p) (hq : SameRow V b q)
    (he : w = reducedColumn D e (p*q)) (hw : w.coeff z = 1)
    (h₀ : ∀ j ∈ D, w.coeff j = 0)
    (h₁ : ∀ j ∈ openRows D a b z, w.coeff j ∈ scalars s) :
    ∀ j ∈ skipRows D a b z, w.coeff j ∈ scalars s := by
  intro j hj
  unfold skipRows at hj
  split at hj
  next hu =>
    obtain ⟨rfl,rfl,rfl,rfl⟩ := hu
    obtain rfl := Finset.mem_singleton.mp hj
    have h₂ := h.third_octic hp hq
    rw [← he] at h₂
    exact next_known h₂ (hr 4 (by decide) 3)
      (show w.coeff 8 ∈ scalars s by rw [hw];exact (scalars s).one_mem)
  split at hj
  next hu =>
    obtain ⟨rfl,rfl,rfl,rfl⟩ := hu
    have ht := hr.twelve h hv hp hq he hw (h₀ 8 (by decide))
      (h₁ 10 (by decide)) (h₁ 9 (by decide))
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact ht.1
    obtain rfl := Finset.mem_singleton.mp hj
    exact ht.2
  exact (Finset.notMem_empty _ hj).elim

theorem Recorded.pay_rows (hr : Recorded s D e) (h : GateRows V D e)
    (hv : Program initial n V) (hp : SameRow V a p) (hq : SameRow V b q)
    (he : w = reducedColumn D e (p*q)) (hm : w.Monic) (hd : w.natDegree = z)
    (h₀ : ∀ j ∈ D, w.coeff j = 0) :
    Known (recordRows s (openRows D a b z) w) w := by
  let t := recordRows s (openRows D a b z) w
  have ht : w.coeff z = 1 := hd ▸ hm.coeff_natDegree
  have hh (j) (hj : j ∈ openRows D a b z) : w.coeff j ∈ scalars t :=
    record_known _ _ hj
  intro j
  rcases lt_trichotomy j z with hj|rfl|hj
  · by_cases hu : j ∈ D
    · rw [h₀ _ hu]; exact (scalars _).zero_mem
    by_cases he' : j ∈ skipRows D a b z
    · exact (hr.mono (incl_record ..)).skipped h hv hp hq he ht h₀ hh j he'
    exact hh j (Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hj,by simp [hu,he']⟩)
  · rw [ht]; exact (scalars _).one_mem
  rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt hj)]
  exact (scalars _).zero_mem

end
end StructureCompetition.PencilSelection
