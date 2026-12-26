import DropUnion.FramePublicAPI
namespace MultiplicationBudget.DropUnion
open Set Filter Topology
noncomputable section

/-- The original sphere of unit vectors in coordinates 6,...,31. -/
def Prop47TailSupport (v:E32) : Prop := ∀ k:Fin 33, k.val<6 ∨ k.val=32 → v k=0

def prop47Pair (k:Fin 33) : Fin 33 :=
  if h : k.val<6 ∨ k.val=32 then k
  else if k.val % 2=0 then ⟨k.val+1, by omega⟩ else ⟨k.val-1, by omega⟩

lemma prop47Pair_involutive : Function.Involutive prop47Pair := by
  intro k
  fin_cases k <;> decide

def prop47PairEquiv : Fin 33≃Fin 33 :=
  ⟨prop47Pair,prop47Pair,prop47Pair_involutive,prop47Pair_involutive⟩

/-- The actual orthogonal complex structure on the 26-dimensional tail, zero off this tail. -/
def prop47J (v:E32) : E32 := fun k=>
  if k.val<6 ∨ k.val=32 then 0
  else if k.val%2=0 then -v (prop47Pair k) else v (prop47Pair k)

theorem prop47J_continuous : Continuous prop47J := by
  refine continuous_pi fun k=>?_ 
  unfold prop47J
  by_cases h:k.val<6 ∨ k.val=32
  · simp only [h];exact continuous_const
  · by_cases he:k.val%2=0
    · simp only [h,he];exact (continuous_apply (prop47Pair k)).neg
    · simp only [h,he];exact continuous_apply (prop47Pair k)

theorem prop47J_support (v:E32) : Prop47TailSupport (prop47J v) := by
  intro k hk
  simp [prop47J,hk]

lemma prop47J_dot (v w:E32) (hv:Prop47TailSupport v) (hw:Prop47TailSupport w) :
    dot33 (prop47J v) (prop47J w)=dot33 v w := by
  unfold dot33
  calc
    _ = ∑ k:Fin 33, v (prop47Pair k)*w (prop47Pair k) := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases h:k.val<6 ∨ k.val=32
      · simp [prop47J,prop47Pair,h,hv k h,hw k h]
      · by_cases he:k.val%2=0 <;> simp [prop47J,h,he]
    _ = _ := prop47PairEquiv.sum_comp (fun k=>v k*w k)

lemma prop47J_skew_term (v:E32) (k:Fin 33) :
    v (prop47Pair k)*prop47J v (prop47Pair k)= -(v k * prop47J v k) := by
  fin_cases k <;> norm_num [prop47J,prop47Pair] <;> ring

theorem prop47J_perp (v:E32) : dot33 v (prop47J v)=0 := by
  let f : Fin 33 → ℝ := fun k => v k * prop47J v k
  have h : (∑ k : Fin 33, f (prop47PairEquiv k)) = ∑ k : Fin 33, f k :=
    prop47PairEquiv.sum_comp f
  have hh : (∑ k : Fin 33, f (prop47PairEquiv k)) = ∑ k : Fin 33, -(f k) := by
    apply Finset.sum_congr rfl
    intro k _
    change v (prop47Pair k) * prop47J v (prop47Pair k) = -(v k * prop47J v k)
    exact prop47J_skew_term v k
  have he := h.symm.trans hh
  rw [Finset.sum_neg_distrib] at he
  change (∑ k : Fin 33, f k) = 0
  linarith only [he]

theorem prop47J_base : prop47J (ebasis (6:Fin 33))=ebasis (7:Fin 33) := by
  ext k
  fin_cases k <;> norm_num [prop47J,prop47Pair,ebasis]

/-- Lift the actual first-six frame and its penultimate sphere vector to the full eight-frame. -/
def prop47JLiftingFrame (v:E32) : Fin 8→E32 := fun i=>
  if h:i.val<6 then ebasis ⟨i.val,by omega⟩
  else if i.val=6 then v else prop47J v

theorem prop47JLiftingFrame_continuous : Continuous prop47JLiftingFrame := by
  refine continuous_pi fun i=>?_ 
  unfold prop47JLiftingFrame
  by_cases h:i.val<6
  · simp only [h];exact continuous_const
  · by_cases h6:i.val=6
    · simp only [h6];exact continuous_id
    · simp only [h,h6];exact prop47J_continuous

theorem prop47JLiftingFrame_valid (v:E32) (hv:Prop47TailSupport v) (hn:normSq33 v=1):
    IsFrame8Pi31 (prop47JLiftingFrame v) := by
  have hj:=prop47J_support v
  have hd:dot33 v v=1:=hn
  have hJ:dot33 (prop47J v) (prop47J v)=1:=(prop47J_dot v v hv hv).trans hd
  have hP:=prop47J_perp v
  have hP':dot33 (prop47J v) v=0:=by rw [dot33_comm];exact hP
  have hl (k:Fin 33) (hk:k.val<6):v k=0:=hv k (Or.inl hk)
  have hlj (k:Fin 33) (hk:k.val<6):prop47J v k=0:=hj k (Or.inl hk)
  refine ⟨?_,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [prop47JLiftingFrame,dot33_ebasis_left,dot33_ebasis_right,ebasis,hd,hJ,hP,hP',hl,hlj]
  · have hv32:v (32:Fin 33)=0:=hv _ (Or.inr rfl)
    have hj32:prop47J v (32:Fin 33)=0:=hj _ (Or.inr rfl)
    intro i
    fin_cases i <;> norm_num [prop47JLiftingFrame,inPi31,ebasis,hv32,hj32]

#print axioms prop47JLiftingFrame_valid
#print axioms prop47JLiftingFrame_continuous
#print axioms prop47J_base
end
end MultiplicationBudget.DropUnion
