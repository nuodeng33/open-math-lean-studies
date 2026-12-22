module

public import StructureCompetition.PencilSelection.HighPivots

/-!
# Normalize the leading two rows without deleting any coefficient

PAIR-OBSTRUCTION.md §§1 and 5. A cap on both simultaneous
readouts and their high-row rank imply the exact row drop. The
extension of the chart away from the incidence is not used here.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def monicAt (j : ℕ) (p : ℝ[X]) := C (p.coeff j)⁻¹ * p
def eraseHead (p q : ℝ[X]) := q - C (q.coeff 24)*monicAt 24 p

structure StandardPair (p q : ℝ[X]) : Prop where
  first : p.Monic
  deg1 : p.natDegree = 24
  second : q.Monic
  deg2 : q.natDegree = 20

variable {V W : Reg} {f g p q t : ℝ[X]} {n : ℕ}

theorem monicAt_coeff (h : p.coeff n ≠ 0) : (monicAt n p).coeff n = 1 := by
  rw [monicAt,coeff_C_mul,inv_mul_cancel₀ h]

theorem monicAt_degree (h : p.coeff n ≠ 0) (hd : p.natDegree ≤ n) :
    (monicAt n p).Monic ∧ (monicAt n p).natDegree = n := by
  have he : (monicAt n p).natDegree ≤ n := (natDegree_C_mul_le _ _).trans hd
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one n he (monicAt_coeff h),
    natDegree_eq_of_le_of_coeff_ne_zero he ((monicAt_coeff h).trans_ne one_ne_zero)⟩

theorem highStrip_drop (hp : p ∈ highStrip 20 t) (ht : t.natDegree = 24)
    (hz : p.coeff 24 = 0) : p.natDegree ≤ 20 := by
  have hb : bounded (belowRow 20) 20 := fun _ h => below_iff.mp h
  rcases high_augment hb (show 20 < t.natDegree by omega) hp with h|h
  · exact below_iff.mp h
  have hn : p ≠ 0 := by intro he; rw [he,natDegree_zero] at h; omega
  exact False.elim ((leadingCoeff_ne_zero.mpr hn)
    (by rw [← coeff_natDegree,h,ht,hz]))

theorem SixPair.drop (A : SixPair V) (hp : p ∈ A.output) (hz : p.coeff 24 = 0) :
    p.natDegree ≤ 20 := by
  obtain ⟨_,ht,ha⟩ := A.strip
  exact highStrip_drop (ha hp) ht hz

theorem eraseHead_coefficient (hp : p.coeff 24 ≠ 0) (q : ℝ[X]) :
    (eraseHead p q).coeff 24 = 0 ∧
      (eraseHead p q).coeff 20 = headMinor p q / p.coeff 24 := by
  constructor
  · rw [eraseHead,coeff_sub,coeff_C_mul,monicAt_coeff hp,mul_one,sub_self]
  rw [eraseHead,monicAt,coeff_sub,coeff_C_mul,coeff_C_mul,headMinor]
  field_simp

theorem SixPair.reduce (A : SixPair V) (hf : f ∈ A.output) (hg : g ∈ A.output)
    (hn : headMinor f g ≠ 0) (df : f.natDegree ≤ 24) (hp : f.coeff 24 ≠ 0) :
    (eraseHead f g).natDegree = 20 ∧
    StandardPair (monicAt 24 f) (monicAt 20 (eraseHead f g)) ∧
    monicAt 24 f ∈ A.output ∧ monicAt 20 (eraseHead f g) ∈ A.output := by
  have ha : monicAt 24 f ∈ A.output := mul_C_mem _ hf
  have hb : eraseHead f g ∈ A.output := A.output.sub_mem hg (mul_C_mem _ ha)
  obtain ⟨hz,he⟩ := eraseHead_coefficient hp g
  have hm := he.trans_ne (div_ne_zero hn hp)
  have hq := A.drop hb hz
  obtain ⟨hf',hd⟩ := monicAt_degree hp df
  obtain ⟨hg',he'⟩ := monicAt_degree hm hq
  exact ⟨natDegree_eq_of_le_of_coeff_ne_zero hq hm,⟨hf',hd,hg',he'⟩,ha,mul_C_mem _ hb⟩

theorem reduced_pair (h : Program initial 6 W) (hf : f ∈ W) (hg : g ∈ W)
    (hn : headMinor f g ≠ 0) (df : f.natDegree ≤ 24) (dg : g.natDegree ≤ 24)
    (hp : f.coeff 24 ≠ 0) :
    (eraseHead f g).natDegree = 20 ∧
    StandardPair (monicAt 24 f) (monicAt 20 (eraseHead f g)) ∧
    monicAt 24 f ∈ W ∧ monicAt 20 (eraseHead f g) ∈ W := by
  obtain ⟨V,A,rfl,_⟩ := pair_trace h hf hg hn df dg
  exact A.reduce hf hg hn df hp

end
end StructureCompetition.PencilSelection
