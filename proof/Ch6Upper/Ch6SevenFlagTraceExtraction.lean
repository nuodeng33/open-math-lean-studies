module
public import Ch6Upper.Ch6SevenFlagActualTrail
public import Mathlib.Data.List.Basic

@[expose] public section

namespace MF25.SevenFlag
open Polynomial MultiplicationBudget
open BudgetAsymptotics.Circuit ReverseBounds KhanBounds
noncomputable section
variable {K : Type} [Field K]

def initialPivots (l : List Edge) : Finset ℕ :=
  l.foldl (fun D e=>insert e.2.2 D) {0,1}

theorem ActualTrail.old_eq {V : Space K} {s : State} (h : ActualTrail V s) :
    s.old=initialPivots s.path := by
  induction h with
  | start => rfl
  | step old data ih =>
    simp only [addEdge,initialPivots,List.foldl_append,List.foldl_cons,List.foldl_nil]
    rw [ih]
    rfl

/-- Recover the exact chronological gate at an identified prefix. Its
entire true enlarged register space lies in the terminal register. -/
theorem ActualTrail.at_prefix {V : Space K} {s : State} (h : ActualTrail V s)
    {pr post : List Edge} {a b z : ℕ} (he : s.path=pr++[(a,b,z)]++post) :
    ∃ (V₀ : Space K) (s₀ : State) (f g v u : K[X]),
      ActualTrail V₀ s₀ ∧ s₀.path=pr ∧ NormalizedStep V₀ s₀.old f g v u ∧
      f.natDegree=a ∧ g.natDegree=b ∧ (f*g-v).natDegree=z ∧
      adjoin V₀ (f*g)≤V := by
  induction h generalizing post with
  | start =>
    change ([] : List Edge)=pr++[(a,b,z)]++post at he
    have hn := congrArg List.length he
    simp at hn
  | @step V s f g v u old data ih =>
    change s.path++[(f.natDegree,g.natDegree,(f*g-v).natDegree)]=_ at he
    rcases List.eq_nil_or_concat' post with rfl|⟨tail,last,rfl⟩
    · simp only [List.append_nil] at he
      obtain ⟨hp,hl⟩ := List.append_inj' he (by rfl)
      have heq : (f.natDegree,g.natDegree,(f*g-v).natDegree)=(a,b,z) := by simpa using hl
      exact ⟨V,s,f,g,v,u,old,hp,data,congrArg Prod.fst heq,
        congrArg (fun e : Edge=>e.2.1) heq,congrArg (fun e : Edge=>e.2.2) heq,le_rfl⟩
    · rw [←List.append_assoc] at he
      obtain ⟨hp,_⟩ := List.append_inj' he (by rfl)
      obtain ⟨W,r,F,G,w,U,hW,hr,hdata,hF,hG,hz,hle⟩ := ih hp
      exact ⟨W,r,F,G,w,U,hW,hr,hdata,hF,hG,hz,hle.trans le_sup_left⟩

/-- A doubling gate whose old pivots lie below the new degree has
normalized leading scalar one, because both actual factors are monic. -/
theorem NormalizedStep.doubling_relation {V : Space K} {D : Finset ℕ}
    {f g v u : K[X]} (h : NormalizedStep V D f g v u) (piv : Pivots V D)
    {z : ℕ} (hz : f.natDegree+g.natDegree=z)
    (hsmall : ∀ d∈D,d<z) : f*g=u+v := by
  have hd : (f*g).natDegree=z := (natDegree_mul h.left.normal.ne_zero h.right.normal.ne_zero).trans hz
  have hv : v.natDegree<z := by
    by_cases h0 : v=0
    · rw [h0,natDegree_zero]
      have := h.left.positive
      omega
    exact hsmall _ (piv.mem h.correction h0)
  have hlc : (f*g-v).leadingCoeff=1 := by
    rw [leadingCoeff_sub_of_degree_lt (degree_lt_degree (hv.trans_eq hd.symm))]
    exact (h.left.normal.mul h.right.normal).leadingCoeff
  have hu := h.normalized
  rw [hlc,inv_one,one_smul] at hu
  exact (sub_eq_iff_eq_add.mp hu.symm)

/-- A concrete chronological doubling path is forced by the finite
literal state table: this is only a 20-state check, not an exhaustive
polynomial proof. -/
def firstFourDoublings : List Edge := [(1,1,2),(2,2,4),(4,4,8),(8,8,16)]

theorem exceptional_path {s : State} (hs : s∈states 4)
    (hd : s.old={0,1,2,4,8,16}) : s.path=firstFourDoublings := by
  simpa [firstFourDoublings] using states4_exceptional_path hs hd

/-- Exact new monic row at a named doubling gate, in the final actual
space together with the two actual factors and old correction. -/
theorem actual_doubling_row {V : Space K} {s : State} (h : ActualTrail V s)
    {pr post : List Edge} {a b z : ℕ} (he : s.path=pr++[(a,b,z)]++post)
    (hz : a+b=z) (hsmall : ∀ d∈initialPivots pr,d<z) :
    ∃ f g u v : K[X], f∈V ∧ g∈V ∧ u∈V ∧ v∈V ∧
      f.Monic ∧ g.Monic ∧ u.Monic ∧ f.natDegree=a ∧ g.natDegree=b ∧ u.natDegree=z ∧
      (∀ j∈initialPivots pr,u.coeff j=0) ∧ f*g=u+v := by
  obtain ⟨W,r,f,g,v,u,hr,hpr,data,hf,hg,hd,hle⟩ := h.at_prefix he
  have hD : r.old=initialPivots pr := hr.old_eq.trans (congrArg initialPivots hpr)
  have hsmall' : ∀ d∈r.old,d<z := by rw [hD]; exact hsmall
  have hsum : f.natDegree+g.natDegree=z := by rw [hf,hg,hz]
  refine ⟨f,g,u,v,hle (old_mem data.left.mem),hle (old_mem data.right.mem),
    hle (by rw [data.span_eq]; exact new_mem W u),hle (old_mem data.correction),
    data.left.normal,data.right.normal,data.monic,hf,hg,data.degree.trans hd,?_,
    data.doubling_relation hr.pivots hsum hsmall'⟩
  rw [←hD]
  exact data.rows

#print axioms ActualTrail.at_prefix
#print axioms actual_doubling_row
#print axioms exceptional_path
end
end MF25.SevenFlag
