module

public import StructureCompetition.PencilSelection.HeadSeries

/-!
# Exclusion of serial programs with fourth peak at most twelve

PAIR-OBSTRUCTION.md §2. The first forbidden Laurent entry is at
power −2, hence index six of the power series. The proof allows
all quartic coefficients and requires no centering in this case.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

variable {f g D : ℝ[X]} {V : Reg}

theorem monic_quotient_small (h : StandardPair f g) (hd : D.natDegree ≤ 4)
    (he : (f-g*D).natDegree ≤ 16) :
    ∃ R : HeadSeries, headQuot f g = headSeries 4 D + PowerSeries.X^8*R := by
  have hh := head_raise he 8
  rw [show 16+8=24 from rfl,head_sub,show headSeries 24 (g*D) =
    headSeries 20 g * headSeries 4 D from head_mul h.deg2.le hd] at hh
  have hf := sub_eq_iff_eq_add.mp hh
  refine ⟨headSeries 16 (f-g*D)*(headSeries 20 g)⁻¹,?_⟩
  rw [headQuot,hf,add_mul,mul_assoc,mul_comm (headSeries 20 g),mul_assoc,
    PowerSeries.mul_inv_cancel _ ((head_constant h.topG).trans_ne one_ne_zero),mul_one,
    add_comm]

theorem serial_A_zero (h : StandardPair f g) (hd : D.natDegree ≤ 4)
    (he : (f-g*D).natDegree ≤ 16) : ratioAt f g 6 = 0 := by
  obtain ⟨R,hr⟩ := monic_quotient_small h hd he
  rw [ratioAt,hr,map_add,PowerSeries.coeff_X_pow_mul',ite_eq_right (by decide : ¬8 ≤ 6),
    add_zero,head_coeff,revAt_eq_self_of_lt (by decide : 4 < 6)]
  exact coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by decide))

theorem SixPair.small_serial {A : SixPair V} (hs : A.serial)
    (ht : A.prefixData.T.height ≤ 12) (hf : f ∈ A.output) (hg : g ∈ A.output)
    (hm : StandardPair f g) : ratioAt f g 6 = 0 := by
  obtain ⟨D,hD,u,hu,v,hv,he⟩ := A.serial_form hs hf hg hm.deg2
  have hd : D.natDegree ≤ 4 := (A.prefixData.L.bound _ hD).trans_eq hs.2.2.1
  have hm' := bounded_mono A.prefixData.T.bound ht
  apply serial_A_zero hm hd
  rw [he,show (g+u)*D+v-g*D=u*D+v by ring]
  exact (natDegree_add_le _ _).trans (max_le
    (natDegree_mul_le.trans (Nat.add_le_add (hm' _ hu) hd)) ((hm' _ hv).trans (by decide)))

theorem CoeffLimit.ratioAt_tendsto {p q : ℕ → ℝ[X]} (hp : CoeffLimit p f) (hq : CoeffLimit q g)
    (h : StandardPair f g) (he : ∀ᶠ n in atTop, StandardPair (p n) (q n)) (k : ℕ) :
    Tendsto (fun n => ratioAt (p n) (q n) k) atTop (𝓝 (ratioAt f g k)) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rw [h.recur k]
    have hs := tendsto_finsetSum (Finset.range k) (fun i hi =>
      (ih i (Finset.mem_range.mp hi)).mul (hq (revAt 20 (k-i))))
    refine ((hp (revAt 24 k)).sub hs).congr' ?_
    filter_upwards [he] with n hn
    exact (hn.recur k).symm

end
end StructureCompetition.PencilSelection
