import CenteredExtract
open Set Polynomial SignBudget
open SignBudget.Pencil SignBudget.Pencil.Compiler
namespace MF01.General
noncomputable section

theorem decodeRow_congr {B B':ℕ→Poly} {n:ℕ} (hB:∀ i<n,B i=B' i)
    (W:Poly) (i:ℕ) : decodeRow B n W i=decodeRow B' n W i := by
  induction n generalizing W with
  | zero => rfl
  | succ n ih =>
    simp only [decodeRow]
    split
    · rfl
    · rw [hB n (by omega)]
      exact ih (fun i hi => hB i (by omega)) _

theorem centerExtract_register {m:ℕ} (z:NormalizedSource m) (hm:2≤m) {j:ℕ} (hj:j≤m) :
    (centerExtract z).register j=rawRegister z (actualCenter z) j := by
  cases j with
  | zero => simp [CenteredData.register,rawRegister,wire,centerExtract]
  | succ j =>
    rw [CenteredData.register,centerExtract_operand z hm (by omega) (by decide : 0<2),
      centerExtract_operand z hm (by omega) (by decide : 1<2),rawRegister_succ_product z _ (by omega)]
    simp

theorem centerExtract_rows {m:ℕ} (z:NormalizedSource m) (hm:2≤m) {r i:ℕ} (hr:r<2*m+1) (hi:i<m+2) :
    (centerExtract z).rows m r i=slots m z.val r i := by
  unfold CenteredData.rows
  by_cases hrow:r<2*m
  · rw [ite_eq_left hrow]
    by_cases hactive:i≤r/2+1
    · rw [ite_eq_left hactive,centerExtract_operand z hm (by omega) (by omega : r%2<2),
        show 2*(r/2)+r%2=r by omega]
      rw [decodeRow_congr (B':=rawRegister z (actualCenter z))
        (fun j hj=>centerExtract_register z hm (by omega))]
      exact shiftedLine_decode z _ (by omega) r i hactive
    · rw [ite_eq_right hactive]
      rfl
  · have he:r=2*m := by omega
    subst r
    rw [ite_eq_right (by omega),ite_eq_left rfl,centerExtract_output z hm,
      decodeRow_congr (B':=rawRegister z (actualCenter z))
        (fun j hj=>centerExtract_register z hm (by omega))]
    exact shiftedLine_decode z _ le_rfl _ _ (by omega)

theorem centerExtract_compile {m:ℕ} (z:NormalizedSource m) (hm:2≤m) :
    (centerExtract z).compile m=z.val := by
  rw [←encode_slots_exact m z.val]
  unfold CenteredData.compile encode
  funext k
  have hd : k.val/(m+2)<2*m+1 := Nat.div_lt_of_lt_mul (by
    have hh:=k.isLt
    unfold width at hh
    exact hh.trans_eq (Nat.mul_comm _ _))
  have hi : k.val%(m+2)<m+2 := Nat.mod_lt _ (by omega)
  exact centerExtract_rows z hm hd hi

theorem centerExtract_normalizedCompile {m:ℕ} (z:NormalizedSource m) (hm:2≤m) :
    (centerExtract z).normalizedCompile m (normalizedLambda_nonzero z)=z :=
  Subtype.ext (centerExtract_compile z hm)

end
end MF01.General
