import CenteredRoundtrip
open Set Polynomial SignBudget
open SignBudget.Pencil SignBudget.Pencil.Compiler
namespace MF01.General
noncomputable section
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure CenteredSmooth (F:E→CenteredData) : Prop where
  ha : ContDiff ℝ 1 (fun x=>(F x).a)
  hb : ContDiff ℝ 1 (fun x=>(F x).b)
  hlam : ContDiff ℝ 1 (fun x=>(F x).lambda)
  hc : ∀ r,ContDiff ℝ 1 (fun x=>(F x).c r)
  hu : ∀ j i,ContDiff ℝ 1 (fun x=>(F x).u j i)
  hd : ∀ j i,ContDiff ℝ 1 (fun x=>(F x).d j i)
  hr : ∀ r,ContDiff ℝ 1 (fun x=>(F x).read r)
  hp : ∀ r i,ContDiff ℝ 1 (fun x=>(F x).pad r i)

lemma CenteredSmooth.N {F:E→CenteredData} (h:CenteredSmooth F) (j:ℕ) :
    CoeffSmooth (fun x=>(F x).N j) := canonicalFlag_smooth (fun x=>(F x).u) (fun x=>(F x).d) h.hu h.hd j

lemma CenteredSmooth.U {F:E→CenteredData} (h:CenteredSmooth F) (j:ℕ) :
    CoeffSmooth (fun x=>(F x).U j) := by
  simp only [CenteredData.U]
  split
  · exact coeffSmooth_const 0
  · exact coeffSmooth_sum _ (fun i _=>coeffSmooth_mul (coeffSmooth_C (h.hu _ _)) (h.N i))

lemma CenteredSmooth.D {F:E→CenteredData} (h:CenteredSmooth F) (j:ℕ) :
    CoeffSmooth (fun x=>(F x).D j) := by
  simp only [CenteredData.D]
  split
  · exact coeffSmooth_const 0
  · split
    · exact coeffSmooth_mul (coeffSmooth_C h.hb) (coeffSmooth_const X)
    · exact coeffSmooth_sum _ (fun i _=>coeffSmooth_mul (coeffSmooth_C (h.hd _ _)) (h.N i))

lemma CenteredSmooth.operand {F:E→CenteredData} (h:CenteredSmooth F) (j b:ℕ) :
    CoeffSmooth (fun x=>(F x).operand j b) := by
  unfold CenteredData.operand
  apply coeffSmooth_add _ (coeffSmooth_C (h.hc _))
  apply coeffSmooth_add (coeffSmooth_add (h.N j) (h.U j))
  split
  · exact h.D j
  · intro n
    simp only [coeff_neg]
    exact (h.D j n).neg

lemma CenteredSmooth.register {F:E→CenteredData} (h:CenteredSmooth F) (j:ℕ) :
    CoeffSmooth (fun x=>(F x).register j) := by
  cases j with
  | zero => exact coeffSmooth_add (coeffSmooth_const X) (coeffSmooth_C h.ha.neg)
  | succ j => exact coeffSmooth_mul (h.operand j 0) (h.operand j 1)

lemma CenteredSmooth.output {F:E→CenteredData} (h:CenteredSmooth F) (m:ℕ) :
    CoeffSmooth (fun x=>(F x).output m) :=
  coeffSmooth_add (coeffSmooth_add (coeffSmooth_mul (coeffSmooth_C h.hlam) (h.N m))
    (coeffSmooth_C (h.hr 0))) (coeffSmooth_sum _ (fun i _=>coeffSmooth_mul (coeffSmooth_C (h.hr _)) (h.N i)))

lemma CenteredSmooth.rows {F:E→CenteredData} (h:CenteredSmooth F) (m r i:ℕ) :
    ContDiff ℝ 1 (fun x=>(F x).rows m r i) := by
  unfold CenteredData.rows
  split
  · split
    · exact decodeRow_smooth _ _ h.register (h.operand _ _) _ _
    · exact h.hp r i
  · split
    · exact decodeRow_smooth _ _ h.register (h.output _) _ _
    · exact h.hp r i

theorem CenteredSmooth.compile {F:E→CenteredData} (h:CenteredSmooth F) (m:ℕ) :
    ContDiff ℝ 1 (fun x=>(F x).compile m) := by
  apply contDiff_pi.mpr
  intro i
  exact h.rows m (i.val/(m+2)) (i.val%(m+2))

end
end MF01.General
