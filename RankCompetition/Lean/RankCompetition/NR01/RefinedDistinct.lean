module

public import RankCompetition.NR01.RefinedCut
public import RankCompetition.NR01.RefinedScale

/-!
The indexed minimum is attained by pairwise distinct nonempty
rectangles. This addresses the stronger convention in which
the cover itself must be a set.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical
namespace RankCompetition.NR01.Refined
variable {m n q t k r : ℕ}

variable {A : Fin n → Fin n → ℝ}

def live (R : Family n (Fin r)) := univ.filter fun a => ∃ i j, R.hits i j a

theorem shrink {R : Family n (Fin r)} (h : Covers R A) : rrcb A ≤ (live R).card := by
  let e : Fin (live R).card ≃ ↥(live R) := (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
  let f : Fin (live R).card → Fin r := fun a => (e a).val
  have kept {a} (ha : ∃ i j, R.hits i j a) : ∃ k, f k = a := by
    let x : ↥(live R) := ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
    exact ⟨e.symm x,congrArg Subtype.val (e.apply_symm_apply x)⟩
  refine Nat.sInf_le (s:={s : ℕ | ∃ T : Family n (Fin s), Covers T A})
    ⟨R.pull f, fun i j a => h.valid i j (f a),?_,?_⟩
  · intro i j he
    obtain ⟨a,ha⟩ := h.support i j he
    obtain ⟨z,hz⟩ := kept ⟨i,j,ha⟩
    exact ⟨z, show R.hits i j (f z) by rwa [hz]⟩
  intro i j p q he
  obtain ⟨a,b,hab,ha,hb⟩ := h.refinement i j p q he
  have lift (c) (hc : R.hits i p c ∨ R.hits j q c) : ∃ x, f x = c :=
    kept (hc.elim (fun u => ⟨i,p,u⟩) (fun u => ⟨j,q,u⟩))
  obtain ⟨x,rfl⟩ := lift a ha
  obtain ⟨y,rfl⟩ := lift b hb
  exact ⟨x,y,fun h => hab (congrArg f h),ha,hb⟩

theorem active {R : Family n (Fin (rrcb A))} (h : Covers R A) (a) :
    ∃ i j, R.hits i j a := by
  have he : live R = univ := eq_of_subset_of_card_le (subset_univ _) (by simpa using shrink h)
  exact (mem_filter.mp (show a ∈ live R by rw [he];exact mem_univ _)).2

def rows (R : Family n (Fin r)) :=
  (univ : Finset (Fin n × Fin r)).filter fun p => R.row p.1 p.2

theorem cut_lt {R : Family n (Fin r)} {x : Fin n} {a : Fin r} (ha : R.row x a) :
    (rows (cut R x a)).card < (rows R).card := by
  apply card_lt_card
  refine ⟨fun i hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.1⟩,?_⟩
  intro h
  have hz : (x,a) ∈ rows R := mem_filter.mpr ⟨mem_univ _,ha⟩
  have hs := (mem_filter.mp (h hz)).2
  exact hs.2.elim (fun hh => hh rfl) (fun hh => hh rfl)

theorem distinct (hn : 3 ≤ n) :
    ∃ R : Family n (Fin (rrcb (slack n))), Covers R (slack n) ∧
      (∀ a, ∃ i j, R.hits i j a) ∧ (∀ a b, a ≠ b → ¬ Same R a b) := by
  let P (k : ℕ) := ∃ R : Family n (Fin (rrcb (slack n))), Covers R (slack n) ∧ (rows R).card = k
  obtain ⟨T,hT⟩ := attained hn
  have hex : ∃ k, P k := ⟨_,T,hT,rfl⟩
  obtain ⟨R,hR,hm⟩ := Nat.find_spec hex
  refine ⟨R,hR,active hR,?_⟩
  intro a b hab he
  obtain ⟨i,j,h⟩ := active hR a
  have hc := cut_valid hab he i hR (upper n hn).nonneg
  have ht := Nat.find_min' hex (show P (rows (cut R i a)).card from ⟨_,hc,rfl⟩)
  exact (cut_lt h.1).not_ge (hm.le.trans ht)

set_option exponentiation.threshold 300 in
/-- An explicit range with a cover using distinct nonempty rectangles
and strictly fewer labels than any real nonnegative factorization. -/
theorem distinct_gap (hn : 2^259 < n) :
    ∃ r, (∃ R : Family n (Fin r), Covers R (slack n) ∧
      (∀ a, ∃ i j, R.hits i j a) ∧ (∀ a b, a ≠ b → ¬ Same R a b)) ∧
        ∀ s, Factors (slack n) s → r < s :=
  ⟨rrcb (slack n),distinct (by omega),fun _ h => wide_gap hn h⟩

end RankCompetition.NR01.Refined
