module

public import RankCompetition.NR01.SubsetArc

/-!
Exact menu thresholds for widths one through six. The construction
works at all widths. The lower bound allows an arbitrary assignment of
columns to dictionaries, including interleaved subsets.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Module Finset
open scoped Classical
namespace RankCompetition.NR01.Restriction
open RankCompetition.NR01.Odd
open StructureCompetition
variable {n j r : ℕ}

def sizeAt (n B a : ℕ) := min (n-a) B

def colAt {B a : ℕ} (l : Fin (sizeAt n B a)) : Fin n :=
  ⟨a+l.val, by have h := l.isLt; unfold sizeAt at h; omega⟩

theorem block (hn : 3 ≤ n) (b t a : ℕ) :
    ∃ (D : Dict n (b+2*t)) (v : Fin (sizeAt n (b*2^t) a) → Coef (b+2*t)),
    ∀ l, readout D (v l) = columns (slack n) (colAt l) := by
  let B := b*2^t
  let k := sizeAt n B a
  let x (i : Fin n) : ℝ := ((2*i.val+1:ℕ) - (2:ℝ) * a) * theta n
  have he (i : Fin n) (l : Fin k) : arc n k x i l = slack n i (colAt l) := by
    simp only [arc,x,slack,entry,colAt]
    push_cast
    congr 2
    ring
  have hf := arc_bound b t (show 0 < n by omega)
    (k:=k) (by unfold k sizeAt;omega) (min_le_right ..)
    (x:=x) (fun i l => by rw [he]; exact (upper n hn).nonneg _ _)
  let : NeZero n := ⟨by omega⟩
  obtain ⟨D,v,h⟩ := normalized (fun i l => (he i l).le.trans (slack_le ..)) hf
  refine ⟨D,v,fun l => ?_⟩
  rw [h]
  exact funext (fun i => he i l)

theorem cover (hn : 3 ≤ n) (hj : 1 ≤ j) (b t : ℕ) (hb : 1 ≤ b)
    (hs : n ≤ j * (b * 2^t)) :
    menuValue (slack n) (b+2*t) j = 0 := by
  let B := b * 2^t
  have hp : 0 < B := by unfold B; positivity
  let σ (l : Fin n) : Fin j := ⟨l.val / B, (Nat.div_lt_iff_lt_mul hp).mpr (l.isLt.trans_le hs)⟩
  let i (l : Fin n) : Fin (sizeAt n B ((σ l).val * B)) :=
    ⟨l.val % B, by
      have h : l.val % B + (σ l).val * B = l.val := Nat.mod_add_div' _ _
      have h' := Nat.mod_lt l.val hp
      unfold sizeAt
      omega⟩
  choose D v hv using fun p : Fin j => block hn b t (p.val*B)
  let : NeZero n := ⟨by omega⟩
  rw [menuValue_zero_iff _ _ hj, outputs_mem]
  refine ⟨D, σ, fun l => v (σ l) (i l), fun l => ?_⟩
  rw [hv]
  have he : colAt (i l) = l := by
    apply Fin.ext
    exact (Nat.add_comm _ _).trans (Nat.mod_add_div' _ _)
  rw [he]

theorem exact_curve (hn : 3 ≤ n) (hj : 1 ≤ j) (hl : 1 ≤ r) (hr : r ≤ 6) :
    menuValue (slack n) r j = 0 ↔ n ≤ j * capacity r := by
  by_cases h : r ≤ 3
  · rw [small_menu_exact hn hj hl h,capacity,ite_eq_left (by omega : r ≤ 4)]
  refine ⟨menu_bound hn hj (by omega) (by omega),?_⟩
  interval_cases r
  · exact by_groups hn hj
  · exact fun he => cover hn hj 3 1 (by decide) he
  · exact fun he => cover hn hj 2 2 (by decide) he

theorem positive_curve (hn : 3 ≤ n) (hj : 1 ≤ j) (hl : 1 ≤ r) (hr : r ≤ 6) :
    0 < menuValue (slack n) r j ↔ j * capacity r < n := by
  let : NeZero n := ⟨by omega⟩
  have h : 0 ≤ menuValue (slack n) r j := by
    rw [menuValue_eq _ _ hj]
    exact Metric.infDist_nonneg
  rw [lt_iff_le_and_ne,and_iff_right h,ne_comm,ne_eq,exact_curve hn hj hl hr,not_le]

/-- Whether a fixed dictionary of width three through twelve fails
on some column. Strict positivity is for the actual menu error. -/
theorem gap (hn : 3 ≤ n) (hj : 1 ≤ j) (hl : 3 ≤ r) (hr : r ≤ 12)
    (h : j * capacity r < n) : 0 < menuValue (slack n) r j := by
  let : NeZero n := ⟨by omega⟩
  have hnne : 0 ≤ menuValue (slack n) r j := by
    rw [menuValue_eq _ _ hj]
    exact Metric.infDist_nonneg
  exact hnne.lt_of_ne fun he => h.not_ge (menu_bound hn hj hl hr he.symm)

theorem from_capacity (hn : 3 ≤ n) (hl : 3 ≤ prediction n - 1)
    (hr : prediction n - 1 ≤ 12)
    (h : capacity (prediction n - 1) < n) : Exact n (prediction n) := by
  rw [exact_iff_gap hn]
  exact gap hn le_rfl hl hr (by simpa)

theorem small_cases (hn : 3 ≤ n) (h : n ≤ 12 ∨ 15 ≤ n ∧ n ≤ 16 ∨
    21 ≤ n ∧ n ≤ 24 ∨ 31 ≤ n ∧ n ≤ 32 ∨ 43 ≤ n ∧ n ≤ 48) :
    Exact n (prediction n) := by
  by_cases h3 : n = 3
  · subst n
    refine ⟨upper 3 hn, fun r h => ?_⟩
    by_contra! he
    have h₂ := by_sperner (j:=1) hn le_rfl ((polygon_threshold hn).mpr
      (Factors.pad h (s:=2) (by exact Nat.le_of_lt_succ (show r < 3 from he))))
    exact (by decide : ¬3 ≤ 1 * Nat.choose 2 (2 / 2)) h₂
  have h' : 4 ≤ n := by omega
  have locked : ∀ m ∈ [4,5,6,7,8,9,10,11,12,15,16,21,22,23,24,31,32,43,44,45,46,47,48],
      3 ≤ prediction m - 1 ∧ prediction m - 1 ≤ 12 ∧ capacity (prediction m - 1) < m := by
    decide
  obtain ⟨hl,hr,hu⟩ := locked n (by simp only [List.mem_cons,List.not_mem_nil];omega)
  exact from_capacity hn hl hr hu

end RankCompetition.NR01.Restriction
