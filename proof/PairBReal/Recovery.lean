module

public import PairBReal.Old

/-! PAIR-CHARTS. Polynomial inversion of all eighteen visible coordinates in the original coefficient space. -/
@[expose] public section
namespace MultiplicationBudget.PairBReal
open Filter Topology Set ABCCommon Polynomial PairB PairPrefix
noncomputable section

variable {p : Base} {u v : Four} {y : Data}
  {f g G D : ℝ[X]} {a b c d e h j k : ℝ}

def slot (G D : ℝ[X]) (i : ℕ) :=
  let p := pivot G D 0 0 0
  row (H p) (small D p) i

def solveBase (G D : ℝ[X]) :=
  pivot G D (slot G D 6) (slot G D 5)
    (slot G D 3 - quartE G D*slot G D 6 - quartD G D*slot G D 5)

def recover (G D : ℝ[X]) : Data :=
  let p := solveBase G D
  (p,restoreRows p (G-core p))

lemma same_pivot (G D : ℝ[X]) (w x y : ℝ) :
    H (pivot G D 0 0 0) = H (pivot G D w x y) ∧
    L (pivot G D 0 0 0) = L (pivot G D w x y) := by
  simp [H,L,Lp,pivot,enter]

lemma slots (h : pivot G D (p 5) (p 6) (p 7) = p) (i : ℕ) :
    slot G D i = row (H p) (small D p) i := by
  have he := same_pivot G D (p 5) (p 6) (p 7)
  rw [h] at he
  simp only [slot,small,he.1,he.2]

lemma restored (h : D-T p ∈ U p) (hm : Matches G D p) :
    solveBase G D = p := by
  have he := hm.known.2
  obtain ⟨h₁,h₂,h₃⟩ := (solve_iff (cap_U _ _ h) (old_missing h)).mp h
  have hd : quartD G D = p 0 := congrFun he 0
  have hf : quartE G D = p 1 := congrFun he 1
  rw [solveBase,slots he 6,slots he 5,slots he 3,h₁,h₂,hf,hd,h₃,he]

theorem Fits.unique (h : Fits y G D) : HeadOK G D ∧ recover G D = y := by
  have he := h.1
  rw [completed,←sub_sub] at he
  exact ⟨h.matches.known.1,by simp only [recover,restored h.2 h.matches,restore_unique he]⟩

theorem recover_fits (hg : Head 20 G) (hd : Head 12 D) (h : HeadOK G D) :
    Fits (recover G D) G D := by
  let p := solveBase G D
  have hm : Matches G D p := pivot_matches h _ _ _
  have hv := hm.primary hg
  have hu := hm.secondary hd
  constructor
  · rw [completed,←sub_sub]
    exact restore_mod p hv.1 hv.2
  apply (solve_iff hu.1 hu.2).mpr
  rw [←slots hm.known.2 6,←slots hm.known.2 5,←slots hm.known.2 3]
  exact ⟨rfl,rfl,rfl⟩

theorem head_iff (hg : Head 20 G) (hd : Head 12 D) :
    HeadOK G D ↔ ∃! y, Fits y G D := by
  constructor
  · exact fun h => ⟨_,recover_fits hg hd h,fun _ hy => hy.unique.2.symm⟩
  rintro ⟨_,h,_⟩
  exact h.unique.1

end
end MultiplicationBudget.PairBReal
