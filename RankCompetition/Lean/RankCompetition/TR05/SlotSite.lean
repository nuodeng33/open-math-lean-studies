module

public import RankCompetition.TR05.SlotIndex
public import RankCompetition.TR05.RowHigh

/-!
A singleton collision is the single mixed chart used to test the
boundary of the original addition map.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Confluence

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Chart
variable {K Q : Type}


variable {P Y I : Type} [Fintype P] [Fintype Y] [DecidableEq P] [Fintype I]
variable (e : P ⊕ P ⊕ Y ≃ I) (C : Chart K Q)

def assign (z : Nodes P Y K) (i : P) (j : I) : Pt K :=
  Sum.elim (fun l => if l=i then (z.1 l).2 else (z.1 l).1)
    (Sum.elim (fun l => if l=i then (z.1 l).1 else (z.1 l).1+(z.1 l).2) z.2)
    (e.symm j)

def give (i : P) (v : I → Pt K) (t : I → ℝ) : Weights P Y K :=
  (fun j => if j=i then ((t (right e j),v (left e j)),(0,v (right e j))) else
     ((t (left e j),v (left e j)),(t (right e j),v (right e j))),
    fun j => (t (rest e j),v (rest e j)))

def special [DecidableEq I] (i : P) : Labels I :=
  ⟨left e i,right e i,(univ.erase (left e i)).erase (right e i),
    apart e i,by simp,by simp⟩

variable [DecidableEq I]

theorem equality (z : Nodes P Y K) (i : P) (v : I → Pt K) (t : I → ℝ) :
    columns C {i} z (give e i v t) =
      C.head (special e i) (assign e z i) v t +
      ∑ j ∈ (special e i).s, C.coeff (assign e z i) v t j := by
  let f := C.coeff (assign e z i) v t
  let R := C.head (special e i) (assign e z i) v t
  let g := block C {i} z
  let u := give e i v t
  have hr : g i (u.1 i) = R := by
    simp [g,u,R,block,Chart.head,give,assign,special,left,right,doublet_apply,tangent_apply]
  have hs : ∑ j, f j = f (left e i) + (f (right e i) + ∑ j ∈ (special e i).s, f j) := by
    rw [← add_sum_erase univ f (mem_univ (left e i)),← add_sum_erase _ f
      (show right e i ∈ univ.erase (left e i) by simp [(apart e i).symm])]
    rfl
  have hm : ∑ j ∈ (univ.erase i), g j (u.1 j) =
      ∑ j ∈ (univ.erase i), (f (left e j) + f (right e j)) := by
    refine sum_congr rfl ?_
    intro j hj
    have h := (mem_erase.mp hj).1
    simp [g,u,f,block,Chart.coeff,give,assign,left,right,splitpair_apply,tangent_apply,h]
  have he : (∑ j, tangent C (z.2 j) (u.2 j)) = ∑ j, f (rest e j) := by
    simp [give,f,u,Chart.coeff,assign,rest,tangent_apply]
  rw [rearrange e,← add_sum_erase univ _ (mem_univ i),← hm,← he] at hs
  rw [columns_apply,← add_sum_erase univ _ (mem_univ i)]
  change g i (u.1 i) + _ + _ = R + ∑ j ∈ (special e i).s, f j
  have h' : (∑ j ∈ univ.erase i, g j (u.1 j)) + ∑ j, tangent C (z.2 j) (u.2 j) =
      ∑ j ∈ (special e i).s, f j := by
    apply add_left_cancel (a:=f (left e i)+f (right e i))
    simpa only [add_assoc] using hs
  rw [add_assoc,hr]
  exact congrArg (R + ·) h'

theorem forced (z : Nodes P Y K) (i : P) (hg : Confluence.Good C {i} z)
    {v : I → Pt K} {t : I → ℝ}
    (ha : t (left e i) = 0)
    (h : Radix.Data C (special e i) (assign e z i) v t) :
    ∀ j, t j = 0 ∧ v j = 0 := by
  have hw : give e i v t = 0 := by
    apply hg
    rw [map_zero,augmented_apply,equality]
    apply Prod.ext
    · funext q
      simpa only [Pi.add_apply,Finset.sum_apply,Prod.fst_zero,Pi.zero_apply] using h q
    · funext j
      by_cases hj : j=i <;> simp [marks,give,hj]
  have hr (j : P) := congrFun (congrArg Prod.fst hw) j
  have hs (j : Y) := congrFun (congrArg Prod.snd hw) j
  intro j
  obtain ⟨u,rfl⟩ := e.surjective j
  rcases u with l | l | l
  · change t (left e l) = 0 ∧ v (left e l) = 0
    by_cases hl : l=i
    · subst l
      have hx := hr i
      simp [give] at hx
      exact ⟨ha,hx.1.2⟩
    simpa [give,hl] using congrArg Prod.fst (hr l)
  · change t (right e l) = 0 ∧ v (right e l) = 0
    by_cases hl : l=i
    · subst l
      have hx := hr i
      simp [give] at hx
      exact ⟨hx.1.1,hx.2⟩
    simpa [give,hl] using congrArg Prod.snd (hr l)
  · change t (rest e l) = 0 ∧ v (rest e l) = 0
    simpa [give] using hs l

end RankCompetition.TR05.Confluence
