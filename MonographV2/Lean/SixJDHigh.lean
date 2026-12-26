import SixWPhysicalBridge
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

/-- Highest F slots forced by the original Y and G leading slots,
including the easily missed odd slot 15. No sample-based assertion. -/
theorem sixQuot_top_five (tau kap v e z xi:ℝ) (Y:Fin 33→ℝ) (G:Fin 13→ℝ)
    (h32:Y 32=1) (h31:Y 31=0) (h30:Y 30=0) (h29:Y 29=1) (h27:Y 27=xi)
    (g12:G 12=1) (g11:G 11=0) (g10:G 10= -1/2) (g9:G 9=v+e) (g7:G 7=z-3*v/2+e) :
    let F:=sixQuot tau kap Y G
    F 20=1 ∧ F 19=0 ∧ F 18=1/2 ∧ F 17=1-v-e ∧
      F 15=xi-z+v/2-2*e+1/2 := by
  dsimp only
  let F:=sixQuot tau kap Y G
  have h32':slotConvolution tau kap F G (32:Fin 34)=Y 32:=sixQuot_high tau kap Y G g12 32 (by decide)
  have h31':slotConvolution tau kap F G (31:Fin 34)=Y 31:=sixQuot_high tau kap Y G g12 31 (by decide)
  have h30':slotConvolution tau kap F G (30:Fin 34)=Y 30:=sixQuot_high tau kap Y G g12 30 (by decide)
  have h29':slotConvolution tau kap F G (29:Fin 34)=Y 29:=sixQuot_high tau kap Y G g12 29 (by decide)
  have h27':slotConvolution tau kap F G (27:Fin 34)=Y 27:=sixQuot_high tau kap Y G g12 27 (by decide)
  have h20:F 20=1:=by
    norm_num [slotConvolution,slotPairCoeff,Fin.sum_univ_succ,g12,h32] at h32'
    exact h32'
  have h19:F 19=0:=by
    norm_num [slotConvolution,slotPairCoeff,Fin.sum_univ_succ,g12,g11,h31,h20] at h31'
    exact h31'
  have h18:F 18=1/2:=by
    norm_num [slotConvolution,slotPairCoeff,Fin.sum_univ_succ,g12,g11,g10,h30,h20,h19] at h30'
    linarith
  have h17:F 17=1-v-e:=by
    norm_num [slotConvolution,slotPairCoeff,Fin.sum_univ_succ,g12,g11,g10,g9,h29,h20,h19,h18] at h29'
    linarith
  have h15:F 15=xi-z+v/2-2*e+1/2:=by
    norm_num [slotConvolution,slotPairCoeff,Fin.sum_univ_succ,g12,g11,g10,g9,g7,h27,h20,h19,h18,h17] at h27'
    linarith
  exact ⟨h20,h19,h18,h17,h15⟩

/-- The five missing high JD equations are structural, not additional
root conditions. Original H,L/T top slots imply them for all q,s
and all later lower pivot corrections. -/
theorem sixJD_top_five (tau kap v e z:ℝ) (J:Fin 13→ℝ) (D:Fin 9→ℝ)
    (j12:J 12=1) (j11:J 11=0) (j10:J 10= -1/2) (j9:J 9=v+e) (j7:J 7=z-3*v/2+e)
    (d8:D 8=1) (d7:D 7=0) (d6:D 6=1) (d5:D 5=v) (d3:D 3=z) :
    slotConvolution tau kap J D 20=1 ∧
    slotConvolution tau kap J D 19=0 ∧
    slotConvolution tau kap J D 18=1/2 ∧
    slotConvolution tau kap J D 17=2*v+e ∧
    slotConvolution tau kap J D 15=2*z-v+2*e := by
  constructor
  · norm_num [slotConvolution,slotPairCoeff,Fin.sum_univ_succ,j12,j11,j10,j9,j7,d8,d7,d6,d5,d3]
  constructor
  · norm_num [slotConvolution,slotPairCoeff,Fin.sum_univ_succ,j12,j11,j10,j9,j7,d8,d7,d6,d5,d3]
  constructor
  · norm_num [slotConvolution,slotPairCoeff,Fin.sum_univ_succ,j12,j11,j10,j9,j7,d8,d7,d6,d5,d3]
  constructor <;> norm_num [slotConvolution,slotPairCoeff,Fin.sum_univ_succ,j12,j11,j10,j9,j7,d8,d7,d6,d5,d3] <;> ring

/-- Exact high-coefficient compatibility follows from the original
e=(1-3v)/2 and z=v+xi/3-e, not from a chosen root. -/
theorem sixJD_high_matches (tau kap v e z xi:ℝ) (F:Fin 21→ℝ) (J:Fin 13→ℝ) (D:Fin 9→ℝ)
    (he:e=(1-3*v)/2) (hz:z=v+xi/3-e)
    (hF:F 20=1 ∧ F 19=0 ∧ F 18=1/2 ∧ F 17=1-v-e ∧ F 15=xi-z+v/2-2*e+1/2)
    (hJD:slotConvolution tau kap J D 20=1 ∧ slotConvolution tau kap J D 19=0 ∧
        slotConvolution tau kap J D 18=1/2 ∧ slotConvolution tau kap J D 17=2*v+e ∧
        slotConvolution tau kap J D 15=2*z-v+2*e) :
    ∀ k:Fin 21,k.val=20∨k.val=19∨k.val=18∨k.val=17∨k.val=15→
      F k=slotConvolution tau kap J D ⟨k.val,by omega⟩ := by
  intro k hk
  rcases hk with h|h|h|h|h
  · have h':k=20:=Fin.ext h; subst k; exact hF.1.trans hJD.1.symm
  · have h':k=19:=Fin.ext h; subst k; exact hF.2.1.trans hJD.2.1.symm
  · have h':k=18:=Fin.ext h; subst k; exact hF.2.2.1.trans hJD.2.2.1.symm
  · have h':k=17:=Fin.ext h; subst k
    change F (17 : Fin 21) = slotConvolution tau kap J D (17 : Fin 22)
    rw [hF.2.2.2.1,hJD.2.2.2.1]; linarith
  · have h':k=15:=Fin.ext h; subst k
    change F (15 : Fin 21) = slotConvolution tau kap J D (15 : Fin 22)
    rw [hF.2.2.2.2,hJD.2.2.2.2]; linarith

#print axioms sixQuot_top_five
#print axioms sixJD_high_matches
end
end ChapterSixVolume
