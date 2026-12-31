import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! Elementary growth of subsets in a finite cyclic group. -/
namespace DiFlow
open Finset
variable {n : ℕ} [NeZero n] {S T : Finset (ZMod n)} {u v : ZMod n}

theorem coordinate (hu : IsUnit u) (x : ZMod n) :
    ∃ i : ℕ, i < n ∧ x = i * u := by
  rcases hu with ⟨a, rfl⟩
  let y := x * (↑(a⁻¹) : ZMod n)
  refine ⟨y.val, y.val_lt, ?_⟩
  rw [ZMod.natCast_zmod_val]
  simp [y,mul_assoc]

omit [NeZero n] in
theorem eqCoord {i j : ℕ} (hu : IsUnit u) (hi : i < n) (hj : j < n)
    (h : (i : ZMod n) * u = (j : ZMod n) * u) : i = j := by
  have hh := congrArg ZMod.val (hu.mul_right_cancel h)
  simpa only [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] using hh

theorem orbit (hs : S.Nonempty) (hu : IsUnit u)
    (h : ∀ x ∈ S, x + u ∈ S) : S = univ := by
  obtain ⟨x,hx⟩ := hs
  have steps (i : ℕ) : x + i * u ∈ S := by
    induction i with
    | zero => simpa using hx
    | succ i ih => simpa [Nat.cast_succ,add_mul,add_assoc] using h _ ih
  refine eq_univ_of_forall fun y => ?_
  obtain ⟨i,_,hi⟩ := coordinate hu (y-x)
  simpa [← hi] using steps i

theorem exit (hs : S.Nonempty) (hn : S.card < n) (hu : IsUnit u) :
    ∃ x ∈ S, x + u ∉ S := by
  by_contra! h
  rw [orbit hs hu h,card_univ,ZMod.card] at hn
  exact Nat.lt_irrefl _ hn

theorem oneStep (hs : S.Nonempty) (hu : IsUnit u) (st : S ⊆ T)
    (ht : ∀ x ∈ S, x + u ∈ T) (hn : S.card < n) : S.card + 1 ≤ T.card := by
  obtain ⟨x,hx,hx'⟩ := exit hs hn hu
  exact card_lt_card ((ssubset_iff_of_subset st).mpr ⟨_,ht x hx,hx'⟩)

theorem twoStep (hs : S.Nonempty) (hu : IsUnit u) (hv : IsUnit v)
    (hne : u ≠ v) (st : S ⊆ T)
    (tu : ∀ x ∈ S, x + u ∈ T) (tv : ∀ x ∈ S, x + v ∈ T)
    (hn : S.card + 2 ≤ n) : S.card + 2 ≤ T.card := by
  by_contra! h
  obtain ⟨x,hx,hx'⟩ := exit hs (by omega) hu
  obtain ⟨y,hy,hy'⟩ := exit hs (by omega) hv
  let a := x + u
  have qa : a ∉ S := hx'
  have he : insert a S = T := by
    apply eq_of_subset_of_card_le (insert_subset (tu x hx) st)
    rw [card_insert_of_notMem qa]
    omega
  have ha : y + v = a := by
    have hyT := tv _ hy
    rw [← he,mem_insert] at hyT
    exact hyT.resolve_right hy'
  have huT := tu _ hy
  rw [← he,mem_insert] at huT
  have hyu := huT.resolve_left fun e => hne (add_left_cancel (e.trans ha.symm))
  have hvT := tv _ hyu
  have eq : y + u + v = a + u := by rw [← ha]; abel
  rw [eq] at hvT
  have hc : insert a S = univ := by
    apply orbit (insert_nonempty _ _) hu
    intro z hz
    rw [he]
    rcases mem_insert.mp hz with hza|hzs
    · exact hza.symm ▸ hvT
    · exact tu _ hzs
  have hc' := congrArg card hc
  rw [card_insert_of_notMem qa,card_univ,ZMod.card] at hc'
  omega

omit [NeZero n]
variable {I : Type*} {A B : Finset I} {w : I → ZMod n}

def sums (w : I → ZMod n) (A : Finset I) : Finset (ZMod n) :=
  A.powerset.image fun s => ∑ i ∈ s, w i

def lim (w : I → ZMod n) (A : Finset I) (b : ℕ) : Finset (ZMod n) :=
  (A.powerset.filter fun s => s.card ≤ b).image fun s => ∑ i ∈ s, w i

theorem memSums {x : ZMod n} :
    x ∈ sums w A ↔ ∃ s ⊆ A, ∑ i ∈ s, w i = x := by
  simp [sums]

theorem memLim {x : ZMod n} {b : ℕ} :
    x ∈ lim w A b ↔ ∃ s ⊆ A, s.card ≤ b ∧ ∑ i ∈ s, w i = x := by
  simp [lim,and_assoc]

theorem seed (w : I → ZMod n) (A : Finset I) : (sums w A).Nonempty :=
  ⟨0, memSums.mpr ⟨∅,empty_subset _,sum_empty⟩⟩

theorem seedL (w : I → ZMod n) (A : Finset I) (b : ℕ) :
    (lim w A b).Nonempty :=
  ⟨0, memLim.mpr ⟨∅,empty_subset _,by simp,sum_empty⟩⟩

theorem mono (w : I → ZMod n) (h : A ⊆ B) : sums w A ⊆ sums w B := by
  intro x hx
  obtain ⟨s,hs,es⟩ := memSums.mp hx
  exact memSums.mpr ⟨s,hs.trans h,es⟩

theorem monoL (w : I → ZMod n) (h : A ⊆ B) {b c : ℕ} (bc : b ≤ c) :
    lim w A b ⊆ lim w B c := by
  intro x hx
  obtain ⟨s,hs,sc,es⟩ := memLim.mp hx
  exact memLim.mpr ⟨s,hs.trans h,sc.trans bc,es⟩

variable [DecidableEq I]

theorem shift {i : I} (hi : i ∉ A) (w : I → ZMod n) :
    ∀ x ∈ sums w A, x + w i ∈ sums w (insert i A) := by
  intro x hx
  obtain ⟨s,hs,rfl⟩ := memSums.mp hx
  refine memSums.mpr ⟨insert i s, insert_subset_insert i hs, ?_⟩
  rw [sum_insert (show i ∉ s from fun m => hi (hs m)),add_comm]

theorem shiftL {i : I} (hi : i ∉ A) (hbi : i ∈ B) (ab : A ⊆ B)
    (w : I → ZMod n) (b : ℕ) :
    ∀ x ∈ lim w A b, x + w i ∈ lim w B (b+1) := by
  intro x hx
  obtain ⟨s,hs,sc,rfl⟩ := memLim.mp hx
  have hsi : i ∉ s := fun m => hi (hs m)
  refine memLim.mpr ⟨insert i s, insert_subset hbi (hs.trans ab), ?_, ?_⟩
  · rw [card_insert_of_notMem hsi]; omega
  · rw [sum_insert hsi,add_comm]

end DiFlow
