module

public import StructureCompetition.IsolatedGaps.Prepared
public import StructureCompetition.PencilSelection.GateBudget

/-! A first pivot of sixty-four can never yield degree fifty-six, even with a cancelling second readout. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module
open scoped Polynomial
noncomputable section

variable {V W : Reg} {p q f g Y Z : ℝ[X]}

theorem Prepared.strip (hv : Prepared .six V) :
    ∃ Y : ℝ[X], Y.natDegree = 32 ∧ V ≤ highStrip 52 (Y*Y) ∧
      ∀ p ∈ V, ∀ q ∈ V, p*q ∈ highStrip 52 (Y*Y) := by
  have h : bounded V 32 := hv.bound
  obtain ⟨k,z,b,hb,rfl⟩ := hv
  let P := chart .six k z (b.coeff 27)
  let Y := header .six z (third k)+b
  have hd : Y.natDegree = 32 := (head_add _ _ _ hb.1).degree
  refine ⟨Y,hd,(below_subset (bounded_mono h (by decide : 32 ≤ 52))).trans le_sup_left,?_⟩
  intro p hp q hq
  have h₁ := h q hq
  obtain ⟨a,ha,c,hc⟩ := mem_augment.mp hp
  obtain ⟨d,hd',e,he⟩ := mem_augment.mp hq
  rw [smul_eq_C_mul] at hc he
  have hu : a.natDegree ≤ 20 := old_bounded P .six _ ha
  have hw : d.natDegree ≤ 20 := old_bounded P .six _ hd'
  exact highStrip_of (t := Y) (s := Y) hc.symm he.symm (by omega) (by omega)

lemma strip_avoid (hy : Y.natDegree = 32) (hz : Z ∈ highStrip 52 (Y*Y)) :
    Z.natDegree ≠ 56 := by
  have hn : Y ≠ 0 := by intro e;rw [e,natDegree_zero] at hy;omega
  have he : (Y*Y).natDegree = 64 := by rw [natDegree_mul hn hn,hy]
  have hb : bounded (belowRow 52) 52 := fun _ h => below_iff.mp h
  rcases high_augment hb (p := Y*Y) (by omega) hz with h|h
  · have := hb _ h
    omega
  omega

theorem no_first (hv : Prepared .six V) (hp : p ∈ V) (hq : q ∈ V)
    (hz : Z ∈ augment V (p*q)) : Z.natDegree ≠ 56 := by
  obtain ⟨Y,hy,he,h⟩ := hv.strip
  exact strip_avoid hy (augment_le he (h p hp q hq) hz)

theorem no_overshoot (hv : Prepared .six V) (hp : p ∈ V) (hq : q ∈ V)
    (hd : (p*q).natDegree = 64) (hf : f ∈ augment V (p*q)) (hg : g ∈ augment V (p*q))
    (hz : Z ∈ augment (augment V (p*q)) (f*g)) : Z.natDegree ≠ 56 := by
  have hb : bounded V 32 := hv.bound
  have he : 32 < (p*q).natDegree := by omega
  have h₀ : bounded (augment V (p*q)) 64 :=
    bounded_augment (bounded_mono hb (by decide)) hd.le
  by_cases hm : f*g ∈ augment V (p*q)
  · exact no_first hv hp hq (augment_le le_rfl hm hz)
  have hh (hbig : 64 < (f*g).natDegree) : Z.natDegree ≠ 56 := by
    rcases high_augment h₀ hbig hz with h|h
    · exact no_first hv hp hq h
    omega
  have ht := positive_operand hf hg hm
  have hn : (f*g).natDegree = f.natDegree+g.natDegree := natDegree_mul
    (by intro e;rw [e,natDegree_zero] at ht;omega) (by intro e;rw [e,natDegree_zero] at ht;omega)
  rcases high_augment hb he hf with h|h
  · rcases high_augment hb he hg with h'|h'
    · obtain ⟨Y,hy,hi,hu⟩ := hv.strip
      exact strip_avoid hy (augment_le (augment_le hi (hu p hp q hq)) (hu f h g h') hz)
    exact hh (by omega)
  exact hh (by omega)

end

end StructureCompetition.IsolatedGaps
