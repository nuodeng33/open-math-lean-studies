import GramTail
namespace MF25.ChapterSix.GramTail
open Polynomial StructureCompetition.PencilSelection MF25.ChapterSix.PackedBudget
open scoped Polynomial
noncomputable section
set_option maxRecDepth 16384
def fiveDoubles : GateWord := [(16,16,32),(8,8,16),(4,4,8),(2,2,4),(1,1,2)]
def threeSquares : GateWord := [(32,32,56),(32,32,48),(32,32,64)]++fiveDoubles

theorem erase_three_squares {V : Reg} (hist : GateHistory threeSquares V) {p : ℝ[X]} (hp : p∈V) :
    ¬ AlgebraicIndependent ℚ (fun i : Fin 57 => p.coeff i.val) := by
  intro hi
  change GateHistory ((32,32,56)::(32,32,48)::(32,32,64)::fiveDoubles) V at hist
  cases hist with
  | @push _ _ x₃ y₃ _ _ _ pv₃ hx₃ hy₃ dx₃ dy₃ _ _ _ =>
    cases pv₃ with
    | @push _ _ x₂ y₂ _ _ _ pv₂ hx₂ hy₂ dx₂ dy₂ _ _ pay₂ =>
      cases pv₂ with
      | @push _ U x₁ y₁ _ _ _ base hx₁ hy₁ dx₁ dy₁ _ _ pay₁ =>
        obtain ⟨e,s,hg,hr,hk⟩ := base.funded
        obtain ⟨ee,_,hg₁,_,_⟩ := pay₁
        obtain ⟨eee,_,hg₂,_,_⟩ := pay₂
        let D := gatePivots fiveDoubles
        let W := hull ⊥ (family D e 32 32)
        have hU : U ≤ W := old_le hg
        have same₁ {f : ℝ[X]} (h : GateInput (augment U (x₁*y₁)) f) (hd : f.natDegree=32) :
            GateInput U f := ⟨(RealHistory.pivot_slice_stable hg hg₁ le_sup_left (hd.trans_lt (by decide))).mp h.mem,
              h.monic,h.positive,h.vanishes⟩
        have same₂ {f : ℝ[X]} (h : GateInput (augment (augment U (x₁*y₁)) (x₂*y₂)) f)
            (hd : f.natDegree=32) : GateInput U f := same₁
              ⟨(RealHistory.pivot_slice_stable hg₁ hg₂ le_sup_left (hd.trans_lt (by decide))).mp h.mem,
                h.monic,h.positive,h.vanishes⟩ hd
        have all : augment (augment (augment U (x₁*y₁)) (x₂*y₂)) (x₃*y₃) ≤ W := by
          apply augment_le
          · apply augment_le
            · exact augment_le hU (in_product hg hx₁ hy₁ dx₁ dy₁ le_rfl)
            exact in_product hg (same₁ hx₂ dx₂) (same₁ hy₂ dy₂) dx₂ dy₂ le_rfl
          exact in_product hg (same₂ hx₃ dx₃) (same₂ hy₃ dy₃) dx₃ dy₃ le_rfl
        obtain ⟨J,r,_,H,R,hnum⟩ := extend blank (s:=s) (L:=family D e 32 32) (by simp [Recorded])
          (family_recorded hr)
        have hf := (R.mono (incl_record s J p)).recover H (all hp) (fun i hi => record_known s p hi)
        have cost := (RealHistory.independent_cost hi hf).trans (record_size ..)
        have card : D.card + (pairRows D 32 32).card = 28 := by decide +kernel
        have cap : gateSpent fiveDoubles ≤ 28 := by decide +kernel
        simp only [family,List.length_append,List.length_map,Finset.length_toList,Finset.card_empty,zero_add] at hnum
        omega

#print axioms erase_three_squares
end
end MF25.ChapterSix.GramTail
