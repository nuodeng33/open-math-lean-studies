module

public import LogRank.Basic
public import StructureCompetition.FiniteCover
public import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset

/-! Exact and subunit-error rectangle menus. Encoding a cell by a
positive integer leaves zero as a common output. Hence the target
and every strategy are nonempty even when the colour class is empty. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank

open StructureCompetition

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- The menu indices are precisely the legal rectangles, including empty ones. -/
abbrev LegalRect (f : X → Y → Bool) (b : Bool) :=
  {R : Set X × Set Y // ∀ x ∈ R.1, ∀ y ∈ R.2, f x y = b}

instance rect_nonempty (f : X → Y → Bool) (b : Bool) : Nonempty (LegalRect f b) :=
  ⟨⟨(∅,∅),fun _ hx => False.elim hx⟩⟩

def cellCode (p : X × Y) : ℝ :=
  ((Fintype.equivFin (X × Y) p).val : ℝ) + 1

def cellTarget (f : X → Y → Bool) (b : Bool) : Set ℝ :=
  insert 0 (cellCode '' {p : X × Y | f p.1 p.2 = b})

def rectStrategy (f : X → Y → Bool) (b : Bool) (R : LegalRect f b) : Set ℝ :=
  insert 0 (cellCode '' (R.val.1 ×ˢ R.val.2))

def menuError (f : X → Y → Bool) (b : Bool) (k : ℕ) :=
  W (rectStrategy f b) (cellTarget f b) k

def MenuBound (f : X → Y → Bool) (b : Bool) (k : ℕ) : Prop :=
  menuError f b k = 0

theorem cellTarget_compact (f : X → Y → Bool) (b : Bool) : IsCompact (cellTarget f b) :=
  (((Set.toFinite _).image _).insert _).isCompact

theorem cellTarget_nonempty (f : X → Y → Bool) (b : Bool) : (cellTarget f b).Nonempty :=
  ⟨0,Set.mem_insert _ _⟩

theorem rectStrategy_nonempty (f : X → Y → Bool) (b : Bool) (R : LegalRect f b) :
    (rectStrategy f b R).Nonempty :=
  ⟨0,Set.mem_insert _ _⟩

theorem cellCode_pos (p : X × Y) : 1 ≤ cellCode p :=
  le_add_of_nonneg_left (Nat.cast_nonneg _)

theorem cellCode_sep {p q : X × Y} (hpq : p ≠ q) : 1 ≤ dist (cellCode p) (cellCode q) := by
  let e := Fintype.equivFin (X × Y)
  have hn : (e p).val ≠ (e q).val := fun h => hpq (e.injective (Fin.ext h))
  rw [Real.dist_eq]
  change 1 ≤ |((e p).val : ℝ) + 1 - ((e q).val + 1 : ℝ)|
  rcases lt_or_gt_of_ne hn with h | h
  · have ht : ((e p).val : ℝ) + 1 ≤ (e q).val := by exact_mod_cast h
    exact le_trans (by linarith only [ht]) (neg_le_abs _)
  have ht : ((e q).val : ℝ) + 1 ≤ (e p).val := by exact_mod_cast h
  exact le_trans (by linarith only [ht]) (le_abs_self _)

variable {f : X → Y → Bool} {b : Bool} {k : ℕ}

theorem missed_cell (R : LegalRect f b) {p : X × Y} (hp : p ∉ R.val.1 ×ˢ R.val.2) :
    1 ≤ strategyErr (rectStrategy f b) R (cellCode p) := by
  rw [strategyErr_eq_infDist_S,Metric.le_infDist (rectStrategy_nonempty f b R)]
  rintro z (rfl | ⟨q,hq,rfl⟩)
  · rw [Real.dist_eq,sub_zero]
    exact (cellCode_pos _).trans (le_abs_self _)
  exact cellCode_sep (fun h => hp (h.symm ▸ hq))

theorem hit_cell_zero (R : LegalRect f b) {p : X × Y} (hp : p ∈ R.val.1 ×ˢ R.val.2) :
    strategyErr (rectStrategy f b) R (cellCode p) = 0 := by
  rw [strategyErr_eq_infDist_S]
  exact Metric.infDist_zero_of_mem (Set.mem_insert_of_mem _ ⟨p,hp,rfl⟩)

theorem rect_adaptive (f : X → Y → Bool) (b : Bool) :
    W_inf (rectStrategy f b) (cellTarget f b) = 0 := by
  obtain ⟨z,hz,he,_⟩ := exists_max_infDist_globalClosure (rectStrategy f b)
    (cellTarget_compact f b) (cellTarget_nonempty f b)
  rw [← he]
  apply Metric.infDist_zero_of_mem
  apply subset_closure
  rcases hz with rfl | ⟨⟨x,y⟩,hxy,rfl⟩
  · exact Set.mem_iUnion.mpr ⟨Classical.arbitrary _,Set.mem_insert _ _⟩
  let R : LegalRect f b := ⟨({x},{y}),by
    intro u hu v hv
    obtain rfl : u = x := hu
    obtain rfl : v = y := hv
    exact hxy⟩
  exact Set.mem_iUnion.mpr ⟨R,Set.mem_insert_of_mem _
    ⟨(x,y),⟨Set.mem_singleton _,Set.mem_singleton _⟩,rfl⟩⟩

theorem menuError_nonneg (f : X → Y → Bool) (b : Bool) (hk : 0 < k) :
    0 ≤ menuError f b k :=
  (rect_adaptive f b).symm.trans_le (W_inf_le_W _ (cellTarget_compact f b)
    (cellTarget_nonempty f b) (rectStrategy_nonempty f b) hk)

/-- All tolerances in the half-open unit interval recover exactly the
same combinatorial cover predicate, including for absent colours. -/
theorem covers_iff_menu_le (f : X → Y → Bool) (b : Bool) (hk : 0 < k)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) :
    Covers f b k ↔ menuError f b k ≤ t := by
  classical
  unfold menuError
  rw [W_le_iff_closed_nbhd_cover _ (cellTarget_compact f b) (cellTarget_nonempty _ _) hk]
  constructor
  · rintro ⟨A,B,h⟩
    let R (i : Fin k) : LegalRect f b :=
      ⟨(A i,B i),fun x hx y hy => (h x y).mpr ⟨i,hx,hy⟩⟩
    have hi : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
    refine ⟨Finset.univ.image R,Finset.univ_nonempty.image _,?_,?_⟩
    · exact Finset.card_image_le.trans (by simp)
    rintro x (rfl | ⟨p,hp,rfl⟩)
    · let i : Fin k := ⟨0,hk⟩
      refine Set.mem_iUnion₂.mpr ⟨R i,Finset.mem_image_of_mem _ (Finset.mem_univ _),?_⟩
      change strategyErr (rectStrategy f b) (R i) 0 ≤ t
      rw [strategyErr_eq_infDist_S,rectStrategy,Metric.infDist_zero_of_mem (Set.mem_insert _ _)]
      exact ht
    obtain ⟨i,hi,hj⟩ := (h p.1 p.2).mp hp
    exact Set.mem_iUnion₂.mpr ⟨R i,Finset.mem_image_of_mem _ (Finset.mem_univ _),
      (hit_cell_zero (R i) (p := p) ⟨hi,hj⟩).trans_le ht⟩
  rintro ⟨T,hT,hcard,hcov⟩
  let _ : Nonempty ↥T := hT.to_subtype
  let e : ↥T ↪ Fin k := T.equivFin.toEmbedding.trans (Fin.castLEEmb hcard)
  let R (i : Fin k) := (Function.invFun e i).val
  refine ⟨fun i => (R i).val.1,fun i => (R i).val.2,fun x y => ⟨fun hxy => ?_,?_⟩⟩
  · have hx : cellCode (x,y) ∈ cellTarget f b := Set.mem_insert_of_mem _ ⟨(x,y),hxy,rfl⟩
    obtain ⟨r,hr,hle⟩ := Set.mem_iUnion₂.mp (hcov hx)
    let v : ↥T := ⟨r,hr⟩
    have eq : R (e v) = r := congrArg Subtype.val (Function.leftInverse_invFun e.injective v)
    refine ⟨e v,?_⟩
    change (x,y) ∈ (R (e v)).val.1 ×ˢ (R (e v)).val.2
    rw [eq]
    by_contra hn
    exact ht'.not_ge ((missed_cell r (p := (x,y)) hn).trans hle)
  rintro ⟨i,hi,hj⟩
  exact (R i).property x hi y hj

theorem covers_iff_menu (f : X → Y → Bool) (b : Bool) {k : ℕ} (hk : 0 < k) :
    Covers f b k ↔ MenuBound f b k := by
  rw [MenuBound,covers_iff_menu_le f b hk le_rfl zero_lt_one]
  exact ⟨fun h => le_antisymm h (menuError_nonneg f b hk),Eq.le⟩

/-- Failure of coverage has a gap of at least one in the book's metric. -/
theorem no_cover_iff_gap (f : X → Y → Bool) (b : Bool) (hk : 0 < k) :
    ¬ Covers f b k ↔ 1 ≤ menuError f b k := by
  constructor
  · intro hn
    exact le_of_not_gt fun h => hn ((covers_iff_menu_le f b hk (menuError_nonneg f b hk) h).mpr le_rfl)
  intro h hc
  exact zero_lt_one.not_ge (h.trans ((covers_iff_menu f b hk).mp hc).le)

/-- The adaptive error is zero. Any positive budget that fails to
cover has a quantitative gap from the adaptive optimum, hence also
gives a lower bound on the one-strategy advantage. -/
theorem no_cover_advantage (hk : 0 < k) (hn : ¬ Covers f b k) :
    1 ≤ Gamma (rectStrategy f b) (cellTarget f b) := by
  have hm : menuError f b k ≤ menuError f b 1 :=
    W_antitone _ (cellTarget_compact f b) (cellTarget_nonempty f b) le_rfl hk
  rw [Gamma,rect_adaptive,sub_zero]
  exact ((no_cover_iff_gap f b hk).mp hn).trans hm

end LogRank
