module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Basic

/-!
# Full coverage by cut positions
CUBIC-MENUS §1. The endpoints are included. All positions are between 0 and n.
-/
@[expose] public section

namespace StructureCompetition.CubicMenus

variable {n N : ℕ}

/-- The positions consistent with i positive and j negative outliers. -/
def CutFits (n i j : ℕ) (p : Fin (n+1)) : Prop :=
  i ≤ p.val ∧ j ≤ n - p.val

def Hits (N : ℕ) (T : Finset (Fin (n+1))) : Prop :=
  ∀ i : ℕ, i ≤ N → ∃ p ∈ T, i ≤ p.val ∧ p.val ≤ i + (n-N)

/-- For smaller sign counts one can increase just the negative count
until the total is N, obtaining a subinterval of admissible cuts. -/
theorem hits_iff_fits (hN : N ≤ n) (T : Finset (Fin (n+1))) :
    Hits N T ↔ ∀ i j : ℕ, i+j ≤ N → ∃ p ∈ T, CutFits n i j p := by
  constructor
  · intro h i j hij
    obtain ⟨p,hp,h₁,h₂⟩ := h i (by omega)
    exact ⟨p,hp,h₁,by omega⟩
  · intro h i hi
    obtain ⟨p,hp,h₁,h₂⟩ := h i (N-i) (by omega)
    exact ⟨p,hp,h₁,by omega⟩

/-- Formula (1), with N the maximum number of strict outliers. -/
def cutCount (n N : ℕ) : ℕ := N / (n-N+1) + 1

theorem cutCount_eq_div (hN : N ≤ n) : cutCount n N = (n+1) / (n-N+1) := by
  unfold cutCount
  rw [← Nat.add_div_right N ((show 0 < n-N+1 by omega)),show N + (n-N+1) = n+1 by omega]

theorem cutCount_gt_one_iff (hN : N ≤ n) : 1 < cutCount n N ↔ n < 2*N := by
  unfold cutCount
  have := Nat.le_div_iff_mul_le (x := 1) (y := N) ((show 0 < n-N+1 by omega))
  rw [Nat.one_mul] at this
  omega

theorem cutCount_pos (n N : ℕ) : 0 < cutCount n N := Nat.succ_pos _

private theorem start_le (q : Fin (cutCount n N)) : q.val * (n-N+1) ≤ N :=
  (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mp (Nat.le_of_lt_succ q.isLt)

/-- One hit in each disjoint interval, counted without multiplicity. -/
theorem lower_bound {T : Finset (Fin (n+1))} (h : Hits N T) :
    cutCount n N ≤ T.card := by
  choose f hf hlo hhi using fun q : Fin (cutCount n N) => h _ (start_le q)
  have sep : ∀ q q' : Fin (cutCount n N), q < q' → (f q).val < (f q').val := by
    intro q q' hq
    have hlt := Nat.mul_le_mul_right (n-N+1) (show q.val+1 ≤ q'.val from hq)
    rw [Nat.succ_mul] at hlt
    exact (hhi q).trans_lt (lt_of_lt_of_le (by omega) (hlo q'))
  let g : Fin (cutCount n N) → T := fun q => ⟨f q,hf q⟩
  have hinj : Function.Injective g := by
    intro q q' he
    have he' : (f q).val = (f q').val := congrArg (fun x : T => x.val.val) he
    rcases lt_trichotomy q q' with hlt | heq | hgt
    · exact False.elim ((sep q q' hlt).ne he')
    · exact heq
    · exact False.elim ((sep q' q hgt).ne he'.symm)
  simpa using Fintype.card_le_of_injective g hinj

/-- The image of the right endpoints in the lower-bound argument. -/
def endpointCuts (n N : ℕ) (hN : N ≤ n) : Finset (Fin (n+1)) :=
  Finset.univ.image fun q : Fin (cutCount n N) =>
    ⟨q.val * (n-N+1) + (n-N),by have := start_le q; omega⟩

theorem endpointCuts_hits (hN : N ≤ n) : Hits N (endpointCuts n N hN) := by
  intro i hi
  let q : Fin (cutCount n N) := ⟨i / (n-N+1),Nat.lt_succ_of_le (Nat.div_le_div_right hi)⟩
  refine ⟨_,Finset.mem_image.mpr ⟨q,Finset.mem_univ _,rfl⟩,?_,?_⟩
  · change i ≤ i / (n-N+1) * (n-N+1) + (n-N)
    have := Nat.div_add_mod' i (n-N+1)
    have := Nat.mod_lt i ((show 0 < n-N+1 by omega))
    omega
  · exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _

theorem endpointCuts_card (hN : N ≤ n) :
    (endpointCuts n N hN).card = cutCount n N := by
  refine le_antisymm ?_ (lower_bound (endpointCuts_hits hN))
  unfold endpointCuts
  exact Finset.card_image_le.trans (by simp)

/-- Exact integer optimization with an explicit optimal menu. -/
theorem exists_hits_iff (hN : N ≤ n) (k : ℕ) :
    (∃ T : Finset (Fin (n+1)), T.card ≤ k ∧ Hits N T) ↔ cutCount n N ≤ k := by
  constructor
  · rintro ⟨T,hT,h⟩
    exact (lower_bound h).trans hT
  · intro hk
    exact ⟨endpointCuts n N hN,(endpointCuts_card hN).trans_le hk,endpointCuts_hits hN⟩

end StructureCompetition.CubicMenus
