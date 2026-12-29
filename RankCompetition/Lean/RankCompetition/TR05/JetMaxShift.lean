module

public import RankCompetition.TR05.JetMaxIterate
public import RankCompetition.TR05.JetPlan

/-!
Move a single incidence from the first full block to the short block. The two initial rows now both carry fewer active centers.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
namespace MaxAxis
open Plane
variable {d N r m : ℕ} {n : Fin d → ℕ} {S : Finset (Fin d)}

variable {s f : ℕ}

def lengths (N s : ℕ) : Option (Option (Fin f)) → ℕ
  | none => s+1
  | some none => N-1
  | some (some _) => N

theorem length_sum (h : 0 < N) :
    (∑ i : Option (Option (Fin f)), lengths N s i) = s+(f+1)*N := by
  rw [Fintype.sum_option,Fintype.sum_option,Nat.succ_mul]
  simp only [lengths,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  omega

def missOne (N : ℕ) : Fin (N-1) ↪ Fin N where
  toFun j := ⟨if j.val = 0 then 0 else j.val+1,by have := j.isLt;split <;> omega⟩
  inj' := by
    intro i j h
    apply Fin.ext
    have he := congrArg Fin.val h
    dsimp at he
    split_ifs at he <;> omega

def stagger (hs : s+2 ≤ N) : Placement (lengths (f:=f) N s) (Fin N) where
  home
    | none => ⟨1,by omega⟩
    | some _ => ⟨0,by omega⟩
  row
    | none => ⟨fun i => ⟨i.val+1,by have := i.isLt;change i.val < s+1 at this;omega⟩,
        fun _ _ h => Fin.ext (Nat.succ.inj (congrArg Fin.val h))⟩
    | some none => missOne N
    | some (some _) => Function.Embedding.refl _
  first := by
    rintro (_|(_|i)) j hj
    · exact Fin.ext (congrArg Nat.succ hj)
    · apply Fin.ext
      change (if j.val = 0 then 0 else j.val+1) = 0
      rw [ite_eq_left hj]
    exact Fin.ext hj

theorem vacancy (hs : s+2 ≤ N) (a : Fin N)
    (h : (fiber (stagger (f:=f) hs).home a).Nonempty) :
    (participants (stagger (f:=f) hs) a).card ≤ f+1 ∧
    (fiber (stagger (f:=f) hs).home a).card ≤ f+1 := by
  have bound (U : Finset (Option (Option (Fin f)))) (i) (hi : i ∉ U) : U.card ≤ f+1 := by
    have hu := card_lt_card (show U ⊂ univ from
      ⟨subset_univ _,fun h' => hi (h' (mem_univ i))⟩)
    rw [card_univ,Fintype.card_option,Fintype.card_option,Fintype.card_fin] at hu
    omega
  suffices ∃ i, i ∉ participants (stagger (f:=f) hs) a by
    obtain ⟨i,hi⟩ := this
    refine ⟨bound _ i hi,bound _ i ?_⟩
    intro hm
    have hx := (mem_filter.mp hm).2
    have hl : 0 < lengths N s i := by
      rcases i with _|(_|i) <;> simp [lengths] <;> omega
    let j : Fin (lengths N s i) := ⟨0,hl⟩
    exact hi (mem_filter.mpr ⟨mem_univ _,j,((stagger hs).first i j rfl).trans hx⟩)
  obtain ⟨i,hi⟩ := h
  have he : a.val = 0 ∨ a.val = 1 := by
    rw [← (mem_filter.mp hi).2]
    cases i <;> simp [stagger]
  rcases he with he|he
  · refine ⟨none,fun ht => ?_⟩
    obtain ⟨j,hj⟩ := (mem_filter.mp ht).2
    have hx := congrArg Fin.val hj
    simp [stagger,he] at hx
  refine ⟨some none,fun ht => ?_⟩
  obtain ⟨j,hj⟩ := (mem_filter.mp ht).2
  have hx := congrArg Fin.val hj
  change (if j.val = 0 then 0 else j.val+1) = a.val at hx
  split at hx <;> omega

end MaxAxis

end RankCompetition.TR05.Jet
