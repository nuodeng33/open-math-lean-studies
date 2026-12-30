import KSFinalLSpin

namespace KSFinal
noncomputable section
namespace Low
open KSFull KSFinal.Actual KSFinal.Quartic KSFinal.Budget Forms KSClifford KSClifford.System

variable {d : ℚ} {I : Type} {K : I → IntermediateField ℚ ℝ}
local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)



abbrev letters4 : List V4 := [0,1,2,3]

theorem shuffled : ∀ i j : V4, i≠j → ∃ k l : V4, k≠l ∧
    List.Perm letters4 [i,j,k,l] := by decide +kernel


namespace Block
variable (U : Block d)


def vol := (U.frame.letters letters4).val
def disc := U.frame.factor letters4

theorem disc_ne : U.disc≠0 := U.frame.factor_ne _

theorem vol_sq : U.vol*U.vol=U.disc • (1:QMat) :=
  U.frame.letters_square _ (by decide)

theorem perm_word (l k : List V4) (h : l.Perm k) :
    ∃ u : ℚ, (U.frame.letters l).val=u • (U.frame.letters k).val := by
  induction h with
  | nil => exact ⟨1,(one_smul ℚ _).symm⟩
  | cons i _ ih =>
    obtain ⟨u,hu⟩ := ih
    exact ⟨u,by rw [Family.letters_cons,Family.letters_cons,hu,mul_smul_comm]⟩
  | swap i j t =>
    by_cases he : i=j
    · subst i
      exact ⟨1,(one_smul ℚ _).symm⟩
    refine ⟨-1,?_⟩
    simp only [Family.letters_cons,neg_one_smul]
    rw [← mul_assoc,U.frame.anti j i (Ne.symm he),neg_mul,mul_assoc]
  | trans _ _ h₁ h₂ =>
    obtain ⟨u,hu⟩ := h₁
    obtain ⟨v,hv⟩ := h₂
    exact ⟨u*v,by rw [hu,hv,smul_smul]⟩

theorem vol_anti (i : V4) : U.letter i*U.vol= -(U.vol*U.letter i) := by
  have hh : i ∈ letters4 := by fin_cases i <;> decide
  have ht := U.frame.letters_sign i letters4 (by decide)
  rw [ite_eq_left (Iff.intro (fun _ => hh) (fun _ => by decide))] at ht
  change U.frame.E i*(U.frame.letters letters4).val = -((U.frame.letters letters4).val*U.frame.E i)
  rw [← U.frame.shift,ht,neg_mul]

theorem vol_compat : U.vol * actual.χ = actual.χ * U.vol.transpose := by
  let J := adjoint (Actual.χ⁻¹) (inv_skew Actual.χ Actual.skew)
  have ht (X : QMat) : J.ρ X = X ↔ X * actual.χ = actual.χ * X.transpose := by
    rw [show J.ρ X = actual.χ*X.transpose*actual.dual by
      rw [show J=adjoint (Actual.χ⁻¹) (inv_skew Actual.χ Actual.skew) from rfl,adjoint_val,
        inv_inv];rfl]
    constructor
    · intro h
      have hm := congrArg (· * actual.χ) h
      rw [mul_assoc _ actual.dual,actual.inverse',mul_one] at hm
      exact hm.symm
    · intro h
      rw [← h,mul_assoc,actual.inverse,mul_one]
  apply (ht _).mp
  unfold vol
  rw [U.frame.word_rev J (fun i => (ht _).mpr (U.letter_chi i)) _ (by decide)]
  norm_num [Family.revSign,letters4]

theorem vol_fixed : fixed U.vol U.pack := by
  apply (fixed_iff _ _).mpr
  rw [pack,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  have h : D₂ U.vol (U.blade i)=0 := by
    rw [D₂,blade,mul_assoc (U.letter i),← U.vol_compat,← mul_assoc (U.letter i),
      U.vol_anti,neg_mul,mul_assoc,add_neg_cancel]
  rw [map_smul,(fixed_iff _ _).mp (fixed_half _ _ (U.skew i) h),smul_zero]

theorem vol_comm (i j : V4) : U.g i j * U.vol = U.vol * U.g i j := by
  rw [g,mul_assoc,U.vol_anti,mul_neg,← mul_assoc,U.vol_anti,neg_mul,neg_neg,mul_assoc]

theorem vol_pair (i j : V4) (h : i≠j) :
    ∃ k l : V4, k≠l ∧ ∃ u : ℚ, U.g i j * U.vol = u • U.g k l := by
  obtain ⟨k,l,hkl,hp⟩ := shuffled i j h
  obtain ⟨u,hu⟩ := U.perm_word _ _ hp
  have hs : U.g i j * U.g i j = U.frame.factor [i,j] • (1:QMat) := by
    have hh := U.frame.letters_square [i,j] (by simp [h])
    simp only [Family.letters_cons,Family.letters_nil,Units.val_one,mul_one] at hh
    exact hh
  have hv : U.vol = u • (U.g i j * U.g k l) := by
    simp only [Family.letters_cons,Family.letters_nil,Units.val_one,mul_one,
      ← Matrix.mul_assoc] at hu
    simp only [vol,letters4,Family.letters_cons,Family.letters_nil,Units.val_one,mul_one,g,← Matrix.mul_assoc]
    exact hu
  refine ⟨k,l,hkl,u * U.frame.factor [i,j],?_⟩
  rw [hv,mul_smul_comm,← mul_assoc,hs,smul_mul_assoc,one_mul,smul_smul]

theorem vol_pair_fixed (i j : V4) (h : i≠j) : fixed (U.g i j * U.vol) U.pack := by
  obtain ⟨k,l,hkl,u,hu⟩ := U.vol_pair i j h
  have hh : row (u • U.g k l) U.pack = u • row (U.g k l) U.pack := by
    apply ext_slab
    intro a b
    rw [slab_row,map_smul,slab_row,D₂,D₂,Matrix.transpose_smul,smul_mul_assoc,
      mul_smul_comm,smul_add]
  rw [hu,fixed,hh,map_smul,show rev (row (U.g k l) U.pack) = -row (U.g k l) U.pack
    from U.pack_fixed k l hkl,smul_neg]

theorem slab_fixed (i j : V4) (h : i≠j) (a b : Ix) :
    D₂ (U.g i j) (slab a b (double U.vol U.pack)) = 0 := by
  exact congrArg (slab a b) (slice_vanish U.sym_pack U.vol_fixed U.vol_sq U.disc_ne
    (U.pack_fixed i j h) (U.vol_pair_fixed i j h) (U.vol_comm i j)) |>.trans (map_zero _)

end Block

end Low
end
end KSFinal
