module

public import MeanPair.NearSquare

/-! MEAN-PAIR. Fourth and fifth products of the square route, including an arbitrary constant in L. -/
@[expose] public section
namespace MultiplicationBudget.MeanPair
open Polynomial ABCCommon Topology Filter Set
noncomputable section

variable {m n k i : ℕ} {M D S T L A U V p q : ℝ[X]}

variable {a b d e u v w z μ : ℝ} {H Y r f g P Q : ℝ[X]}

lemma fourth_square (hh : Centered 8 H) (hl : Centered 4 L)
    (hq : Q.natDegree ≤ 6) (hr : residue H (L.coeff 2) (L.coeff 1) ≠ 0) :
    Fourth H (H*L+Q) := by
  have eq : H*quart (L.coeff 2) (L.coeff 1)-(H*L+Q) = -(C (L.coeff 0)*H)-Q := by
    have h : quart (L.coeff 2) (L.coeff 1) = L-C (L.coeff 0) := by
      rw [eq_sub_iff_add_eq]
      exact (quart_expansion hl).symm
    rw [h]
    ring
  apply fourth_correct hh hr
  · rw [eq]
    exact (natDegree_sub_le ..).trans (max_le (by
      rw [natDegree_neg];exact (natDegree_C_mul_le ..).trans hh.cap) (hq.trans (by decide)))
  rw [eq,coeff_sub,coeff_neg,coeff_C_mul,show H.coeff 7 = 0 from hh.center,
    coeff_eq_zero_of_natDegree_lt (hq.trans_lt (by decide : 6 < 7))]
  ring

lemma square_mate (hh : Centered 8 H) (g : ℝ[X]) (hg : g ∈ E) (c : ℝ) :
    H-C c*g ∈ addRow E H ∧ (H-C c*g).natDegree = 8 := by
  have ht : g.natDegree ≤ 4 := grow_E.cap _ hg
  refine ⟨(addRow E H).sub_mem (newRow _ _) (oldRow (cMul _ hg)),?_⟩
  rw [natDegree_sub_eq_left_of_natDegree_lt
    ((natDegree_C_mul_le ..).trans_lt (ht.trans_lt
      ((by decide : 4 < 8).trans_eq hh.toTop.degree.symm))),hh.toTop.degree]

lemma square_identity (H L Z P Q : ℝ[X]) {t : ℝ} (ht : t ≠ 0) :
    H^2+P = (H-C t⁻¹*(L+Z))*(H-C t⁻¹*(L-Z))+
      (C (2*t⁻¹)*(H*L+Q) - (C t⁻¹)^2*(squareTarget L P Q t-Z^2)) := by
  have h : C t * C t⁻¹ = 1 := by rw [←map_mul,mul_inv_cancel₀ ht,map_one]
  simp only [squareTarget,map_mul,map_pow,map_ofNat]
  linear_combination (2*C t⁻¹*Q-(C t*C t⁻¹+1)*P)*h

theorem second_exact (hh : Centered 8 H) (hl : Centered 4 L)
    (hp : P.natDegree ≤ 6) (hq : Q.natDegree ≤ 6)
    (hr : residue H (L.coeff 2) (L.coeff 1) ≠ 0) : via 8 8 H (H^2+P) (H*L+Q) := by
  have ht : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 := self_mem_nhdsWithin
  obtain ⟨t,ht,Z,hz,he⟩ := (ht.and ((near_square hh hl hp hq hr).filter_mono
    nhdsWithin_le_nhds)).exists
  have hL := mem_E hl.cap hl.center
  obtain ⟨h₁,hf⟩ := square_mate hh _ (E.add_mem hL hz) t⁻¹
  obtain ⟨h₂,hg⟩ := square_mate hh _ (E.sub_mem hL hz) t⁻¹
  refine ⟨hh,fourth_square hh hl hq hr,_,oldRow h₁,_,oldRow h₂,hf,hg,?_⟩
  rw [square_identity H L Z P Q ht]
  have hu : (C t⁻¹)^2*(squareTarget L P Q t-Z^2) ∈ addRow E H := by
    rw [← map_pow]
    exact cMul _ he
  exact (addRow _ _).add_mem (newRow _ _)
    (oldRow ((addRow _ _).sub_mem (cMul _ (newRow _ _)) (oldRow hu)))

end
end MultiplicationBudget.MeanPair
