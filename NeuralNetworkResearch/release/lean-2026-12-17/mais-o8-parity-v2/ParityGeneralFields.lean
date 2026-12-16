import ParityGeneralShape
/-! # Orthogonal masked vector fields at the finite separator limit -/
noncomputable section
namespace MAIS.CoinLine.ParityGeneral
open Mixed Finset Filter Real Set
open scoped Topology
open Parity (State a u sep dominated_increment convergence_of_increment sign_persistence)

variable {L : ℕ} {ε : ℝ}


def moments (L : ℕ) (ε : ℝ) (F : Finset (Datum L)) : Hidden :=
  (∑ i ∈ F, weight ε i/2*label i,
   ∑ i ∈ F, weight ε i/2*label i*(p i:ℝ),
   ∑ i ∈ F, weight ε i/2*label i*(c i:ℝ))
def later (L : ℕ) (U : Hidden) (F : Finset (Datum L)) :=
  live L U ⊆ F ∧ ∀ i ∈ F, i ∉ live L U → g U i = 0

theorem field_moments (F : Finset (Datum L)) (z : Point) :
    maskField L ε F z = gate (moments L ε F) z := by
  unfold maskField moments gate
  simp only [Finset.sum_mul,←Finset.sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold ip x
  ring

theorem moment_balance {U : Hidden} {F : Finset (Datum L)}
    (hb : balanced L ε U) (hf : later L U F) : plane U (moments L ε F) = 0 := by
  have hh : plane U (moments L ε F) = ∑ i ∈ F, weight ε i/2*label i*g U i := by
    unfold plane moments
    simp only [Finset.mul_sum,←Finset.sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [g,gate,x]
    ring
  rw [hh]
  have ht (i : Datum L) : weight ε i/2*label i*g U i = (1/2:ℝ)*(weight ε i*label i*g U i) := by ring
  simp only [ht,←mul_sum]
  rw [←sum_subset hf.1 (by intro i hi hj; rw [hf.2 i hi hj,mul_zero]),balance_on_mask hb,mul_zero]

theorem later_eventually {Y : ℕ → State} {U : Hidden}
    (hu : Tendsto (fun n => u (Y n)) atTop (𝓝 U)) :
    ∀ᶠ n in atTop, later L U (live L (u (Y n))) := by
  filter_upwards [visible (L:=L) hu] with n hn
  refine ⟨fun i hi => ?_,fun i hi hj => ?_⟩
  · exact (hn i (mem_live.mp hi).ne').mpr hi
  · by_contra! h
    exact hj ((hn i h).mp hi)

theorem mask_gate (hL : 8 ≤ L) {U : Hidden} {l : ℝ} (hs : widthShape L U l) (hb : U.2.1 ≠ 0)
    (hm : -1/2 < l) {i : Datum L} (hi : g U i = 0) {F : Finset (Datum L)}
    (hb' : balanced L ε U) (hF : later L U F) :
    maskField L ε F (x i) = coeffA L l (p i) (c i)*maskField L ε F (probe L) +
       (c i:ℝ)*coeffF L l*sep (moments L ε F) := by
  rw [shape_gate hs] at hi
  have ht : (p i:ℝ)+l*c i=hR L := sub_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left hb)
  have he : plane U (moments L ε F) = U.2.1*residue L l (moments L ε F) := by
    rw [residue]; unfold plane normal; rw [hs.1,hs.2];ring
  have hn : residue L l (moments L ε F) = 0 :=
    (mul_eq_zero.mp (he.symm.trans (moment_balance hb' hF))).resolve_left hb
  have hf := gate_repr hL hm ht (moments L ε F)
  rw [hn,mul_zero,add_zero] at hf
  simpa only [field_moments,probe_pair,x,dot] using hf

theorem eventual_sign_family {Y : ℕ → State} {U : Hidden}
    (hz : Tendsto (fun n => a (Y n)) atTop (𝓝 0))
    (hu : Tendsto (fun n => u (Y n)) atTop (𝓝 U))
    {z : Point} (h : ∀ F : Finset (Datum L), later L U F → 0 < maskField L ε F z) :
    ∀ᶠ n in atTop, 0 < vectorField L ε (Y n) z := by
  have hh (F : Finset (Datum L)) : ∀ᶠ n in atTop, later L U F → live L (u (Y n)) = F →
      0 < vectorField L ε (Y n) z := by
    by_cases hF : later L U F
    · filter_upwards [(convergence_on_mask (F:=F) hz hu z).eventually (lt_mem_nhds (h F hF))]
        with n hn _ hj
      simpa only [vectorField,hj] using hn
    · exact Eventually.of_forall fun _ g => (hF g).elim
  filter_upwards [eventually_all.mpr hh,later_eventually (L:=L) hu] with n hn he
  exact hn (live L (u (Y n))) he rfl

#print axioms mask_gate
#print axioms eventual_sign_family


end MAIS.CoinLine.ParityGeneral
