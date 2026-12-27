import SixConvolution
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxRecDepth 5000
set_option maxHeartbeats 4000000
theorem seven_high_pivots (tau rho h v d e w ξ a : ℝ)
    (F : Fin 25→ℝ) (G : Fin 21→ℝ)
    (hd : d = -4*h/3) (he : e=(a-4*v)/3) (hw : w=h*(v-e)+ξ/4)
    (hf24 : F 24=1) (hf23 : F 23=0) (hf22 : F 22=2*(h+d))
    (hf21 : F 21=2*(v+e)) (hf19 : F 19=2*(w+h*e+v*d)+2*(h+d)*(v+e))
    (hg20 : G 20=1) (hg19 : G 19=0) (hg18 : G 18=2*h+d)
    (hg17 : G 17=2*v+e) (hg15 : G 15=(w+h*e+v*d)+w+(h+d)*v+(v+e)*h) :
    slotConvolution tau rho F G 44=1 ∧
    slotConvolution tau rho F G 43=0 ∧
    slotConvolution tau rho F G 42=0 ∧
    slotConvolution tau rho F G 41=a ∧
    slotConvolution tau rho F G 39=ξ := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;>
    norm_num [slotConvolution,slotPairCoeff,Fin.sum_univ_succ,hf24,hf23,hf22,hf21,hf19,hg20,hg19,hg18,hg17,hg15,hd,he,hw] <;> ring
#print axioms seven_high_pivots
end
end ChapterSixVolume
