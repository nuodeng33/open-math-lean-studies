import AffinePrefixUniform
import AffinePrefixTranslate22
namespace StructureCompetition.PrefixFamilies
open Polynomial Filter Topology
open scoped Polynomial
noncomputable section
def transL (Y W : ℝ[X]) (k : ℕ) := (W^2-Y).coeff k+W.coeff (k-1)-W.coeff 10*W.coeff k
def transM (W : ℝ[X]) (k : ℕ) := 2*W.coeff k
theorem trans_norm_rows {Y W : ℝ[X]} (root : RootAtInfinity 11 Y W)
    (z : ℝ) (hz : z≠0) (k : ℕ) (h1 : 3≤k) (h2 : k≤10) :
    normRows (transH Y W z) k = rowFam (transL Y W) (transM W) z⁻¹ k := by
  rw [normRows,transH_Z root,transH_coeff _ _ _ _ (by omega),rowFam,ite_eq_left ⟨h1,h2⟩]
  unfold transL transM
  interval_cases k <;> norm_num <;> field_simp <;> ring
theorem trans_norm_E {Y W : ℝ[X]} (root : RootAtInfinity 11 Y W)
    (z : ℝ) (hz : z≠0) :
    let H := transH Y W z
    let h := rowFam (transL Y W) (transM W) z⁻¹
    normE5 (normRows H)=normE5 h ∧ normE4 (normRows H)=normE4 h ∧
      normE3 (normRows H)=normE3 h := by
  dsimp only
  simp only [normE5,normE4,normE3,normJ6,normC,normB,normL,normY,
    trans_norm_rows root z hz 3 (by decide) (by decide),
    trans_norm_rows root z hz 4 (by decide) (by decide),
    trans_norm_rows root z hz 5 (by decide) (by decide),
    trans_norm_rows root z hz 6 (by decide) (by decide),
    trans_norm_rows root z hz 7 (by decide) (by decide),
    trans_norm_rows root z hz 8 (by decide) (by decide),
    trans_norm_rows root z hz 9 (by decide) (by decide),
    trans_norm_rows root z hz 10 (by decide) (by decide)]
  exact ⟨True.intro,True.intro,True.intro⟩
theorem trans_E_rows {Y W : ℝ[X]} (root : RootAtInfinity 11 Y W)
    (z : ℝ) (hz : z≠0) :
    let E := lowerRemainder (transH Y W z)
    let h := rowFam (transL Y W) (transM W) z⁻¹
    E.coeff 5=z^7*normE5 h ∧ E.coeff 4=z^8*normE4 h ∧ E.coeff 3=z^9*normE3 h := by
  let H := transH Y W z
  let h := rowFam (transL Y W) (transM W) z⁻¹
  let E := lowerRemainder H
  obtain ⟨e5,e4,e3⟩ := trans_norm_E root z hz
  have hzH : armZ H=z := transH_Z root z
  have h5 := normalize_E5 H (hzH.trans_ne hz)
  have h4 := normalize_E4 H (hzH.trans_ne hz)
  have h3 := normalize_E3 H (hzH.trans_ne hz)
  change E.coeff 5/(armZ H)^7=normE5 (normRows H) at h5
  change E.coeff 4/(armZ H)^8=normE4 (normRows H) at h4
  change E.coeff 3/(armZ H)^9=normE3 (normRows H) at h3
  rw [hzH,e5,div_eq_iff (pow_ne_zero _ hz)] at h5
  rw [hzH,e4,div_eq_iff (pow_ne_zero _ hz)] at h4
  rw [hzH,e3,div_eq_iff (pow_ne_zero _ hz)] at h3
  exact ⟨h5.trans (mul_comm ..),h4.trans (mul_comm ..),h3.trans (mul_comm ..)⟩
theorem trans_disc_rel {Y W : ℝ[X]} (root : RootAtInfinity 11 Y W)
    (A z : ℝ) (hz : z≠0) :
    let E := lowerRemainder (transH Y W z)
    let h := rowFam (transL Y W) (transM W) z⁻¹
    4*(10*E.coeff 5)*(E.coeff 3-A*E.coeff 5)-(4*E.coeff 4)^2 =
      z^16*normalizedDisc A h z⁻¹ := by
  dsimp only
  obtain ⟨h5,h4,h3⟩ := trans_E_rows root z hz
  rw [h5,h4,h3,normalizedDisc]
  field_simp
  ring
theorem trans_two_signs {Y W : ℝ[X]} (root : RootAtInfinity 11 Y W) (A : ℝ) :
    (∃ z, let E := lowerRemainder (transH Y W z)
      0<10*E.coeff 5 ∧ 0<4*(10*E.coeff 5)*(E.coeff 3-A*E.coeff 5)-(4*E.coeff 4)^2) ∧
    (∃ z, let E := lowerRemainder (transH Y W z)
      10*E.coeff 5<0 ∧ 0<4*(10*E.coeff 5)*(E.coeff 3-A*E.coeff 5)-(4*E.coeff 4)^2) := by
  obtain ⟨u,hu,hp,hn⟩ := normalized_two_sides A (transL Y W) (transM W)
  constructor
  · let z := u⁻¹
    have hz : 0<z := inv_pos.mpr hu
    have hzu : z⁻¹=u := inv_inv u
    refine ⟨z,?_⟩
    dsimp only
    have h5 := (trans_E_rows root z hz.ne').1
    have hD := trans_disc_rel root A z hz.ne'
    constructor
    · rw [h5,hzu]
      exact mul_pos (by norm_num) (mul_pos (pow_pos hz _) hp.1)
    · rw [hD,hzu]
      exact mul_pos (pow_pos hz _) hp.2
  · let z := (-u)⁻¹
    have hz : z<0 := by dsimp [z];rw [inv_neg];exact neg_lt_zero.mpr (inv_pos.mpr hu)
    have hzu : z⁻¹ = -u := inv_inv (-u)
    refine ⟨z,?_⟩
    dsimp only
    have h5 := (trans_E_rows root z hz.ne).1
    have hD := trans_disc_rel root A z hz.ne
    have z7 : z^7<0 := by
      have e : 0<(-z)^7 := pow_pos (neg_pos.mpr hz) _
      rw [neg_pow] at e
      norm_num at e
      linarith
    have z16 : 0<z^16 := by rw [show 16=8*2 by norm_num,pow_mul];exact sq_pos_of_ne_zero (pow_ne_zero _ hz.ne)
    constructor
    · rw [h5,hzu]
      exact mul_neg_of_pos_of_neg (by norm_num) (mul_neg_of_neg_of_pos z7 hn.1)
    · rw [hD,hzu]
      exact mul_pos z16 hn.2
#print axioms trans_two_signs
end
end StructureCompetition.PrefixFamilies
