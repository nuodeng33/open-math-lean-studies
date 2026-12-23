module

public import StructureCompetition.BinaryForms.MeanDifferences

/-! A finite family of translates tests the entire circle with no appeal to a uniform lower bound for the angular normalizer. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

open MeasureTheory

theorem finite_mean_cover {ι : Type*} [Fintype ι] (f : ι → ℝ → ℝ) {A M : ℝ}
    (hc : ∀ i, Continuous (f i))
    (hm : ∀ i, (∫ s : ℝ in (0)..(2*π), f i s)=M)
    (hn : ∀ i s, 0≤f i s)
    (hh : ∀ s∈Icc 0 (2*π), ∃ i, A≤f i s) :
    2*π*A≤Fintype.card ι*M := by
  have hs : Continuous (fun s => ∑ i, f i s) := continuous_finsetSum _ (fun i _ => hc i)
  have he : (∫ _ : ℝ in (0)..(2*π), A)≤∫ s : ℝ in (0)..(2*π), ∑ i, f i s := by
    apply intervalIntegral.integral_mono_on (by positivity)
      (continuous_const.intervalIntegrable _ _) (hs.intervalIntegrable _ _)
    intro s ht
    obtain ⟨i,hi⟩ := hh _ ht
    exact hi.trans (Finset.single_le_sum (fun j _ => hn j s) (Finset.mem_univ i))
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,
    intervalIntegral.integral_finsetSum (fun i _ => (hc i).intervalIntegrable _ _)] at he
  simpa only [hm,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using he

theorem paired_cover {d : ℕ} {J : List ℝ} (hm : 280*J.length<d) (t : ℝ) :
    2*π*exp (-54*d/1000) ≤ 513*(J.length+1:ℝ)*
      (meanWeight d*paired (shiftList (meshWidth d) J) (planePower d) (cis t)) := by
  let V := shiftList (meshWidth d) J
  let I := Fin 513 × Fin (J.length+1)
  let a (i : I) := gridShift t J.length i.1 i.2
  let f (i : I) (s : ℝ) := paired V (fun z => |coordAt (s+a i) z|^d) (cis t)
  have hh (s) (hs : s∈Icc 0 (2*π)) : ∃ i, exp (-54*d/1000)≤f i s := by
    obtain ⟨k,hk,j,hj,hv⟩ := projection_witness hm t hs
    exact ⟨(⟨k,hk⟩,⟨j,by omega⟩),hv⟩
  have hd : 0<d := by omega
  have hv : 2*V.length≤d := by rw [shift_length];omega
  have he := finite_mean_cover f (fun i => (paired_mean d V (a i) (cis t)).1)
    (fun i => (paired_mean d V (a i) (cis t)).2)
    (fun i s => projection_nonnegative hv (shift_norm (mesh_pos hd) J) _ _) hh
  simp only [I,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_add,Nat.cast_one] at he
  exact_mod_cast he

end
end StructureCompetition.BinaryForms
