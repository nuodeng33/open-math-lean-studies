import SixPivotArithmetic
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 1000000

/-- Original 20 descending source assignments; the initial slot zero
remains arbitrary zero readout. Index p=0 sets F20 from Y32. -/
def sixQuotStage (tau kap:ℝ) (Y:Fin 33→ℝ) (G:Fin 13→ℝ) : ℕ→(Fin 21→ℝ)
  | 0 => fun _=>0
  | p+1 => 
    let F:=sixQuotStage tau kap Y G p
    if hp:p<20 then
      let j:Fin 21:=⟨20-p,by omega⟩
      let k:Fin 33:=⟨32-p,by omega⟩
      let r:=Y k-slotConvolution tau kap F G ⟨k.val,by omega⟩
      Function.update F j r
    else F

theorem sixQuotStage_invariant (tau kap:ℝ) (Y:Fin 33→ℝ) (G:Fin 13→ℝ)
    (hg:G ⟨12,by decide⟩=1) (p:ℕ) (hp:p≤20) :
    (∀ j:Fin 21,j.val≤20-p→sixQuotStage tau kap Y G p j=0) ∧
    (∀ k:Fin 33,32-p<k.val→
      slotConvolution tau kap (sixQuotStage tau kap Y G p) G ⟨k.val,by omega⟩=Y k) := by
  induction p with
  | zero =>
    refine ⟨fun j _=>rfl,?_⟩
    intro k hk; omega
  | succ p ih =>
    have hp':p<20:=by omega
    obtain ⟨hlo,hhi⟩:=ih (by omega)
    let F:=sixQuotStage tau kap Y G p
    let j:Fin 21:=⟨20-p,by omega⟩
    let k:Fin 33:=⟨32-p,by omega⟩
    let r:=Y k-slotConvolution tau kap F G ⟨k.val,by omega⟩
    have hs:sixQuotStage tau kap Y G (p+1)=Function.update F j r:=by
      simp [sixQuotStage,hp',F,j,k,r]
    rw [hs]
    constructor
    · intro l hl
      have hne:l≠j:=by intro he; have hh:=congrArg Fin.val he; dsimp [j] at hh; omega
      rw [Function.update_of_ne hne]
      exact hlo l (by omega)
    · intro l hl
      by_cases hgt:32-p<l.val
      · rw [slotConvolution_update_left_above tau kap F G j r ⟨l.val,by omega⟩
          (by dsimp [j]; omega)]
        exact hhi l hgt
      · have he:l=k:=by apply Fin.ext; dsimp [k]; omega
        subst l
        have hFj:F j=0 := hlo j (by simp [j])
        rw [slotConvolution_update_left_topEven tau kap F G j r ⟨12,by decide⟩ ⟨k.val,by omega⟩
          (by decide) (by decide) (by dsimp [j,k]; omega),hg,hFj]
        dsimp [r,F]
        ring

def sixQuot (tau kap:ℝ) (Y:Fin 33→ℝ) (G:Fin 13→ℝ) : Fin 21→ℝ :=
  sixQuotStage tau kap Y G 20

/-- All original high quotient residuals vanish without testing a
single parameter value. The only premise is original monic G12=1. -/
theorem sixQuot_high (tau kap:ℝ) (Y:Fin 33→ℝ) (G:Fin 13→ℝ)
    (hg:G ⟨12,by decide⟩=1) (k:Fin 33) (hk:12<k.val) :
    slotConvolution tau kap (sixQuot tau kap Y G) G ⟨k.val,by omega⟩=Y k :=
  (sixQuotStage_invariant tau kap Y G hg 20 (by decide)).2 k (by simpa using hk)

theorem sixQuot_zero (tau kap:ℝ) (Y:Fin 33→ℝ) (G:Fin 13→ℝ)
    (hg:G ⟨12,by decide⟩=1) : sixQuot tau kap Y G ⟨0,by decide⟩=0 :=
  (sixQuotStage_invariant tau kap Y G hg 20 (by decide)).1 ⟨0,by decide⟩ (by decide)

#print axioms sixQuotStage_invariant
#print axioms sixQuot_high
end
end ChapterSixVolume
