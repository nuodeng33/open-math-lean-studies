import Slots
import Observed
import Mathlib.Data.Multiset.Replicate

namespace SixRows

open Atom

variable {V I : Type*} [Fintype V] [Fintype I]

def baseCost (m : V → ℕ) (a : I → ℤ) : ℕ := (∑ v, m v) + cost a

def prepare (m : V → ℕ) (a : I → ℤ) : Multiset (Atom V I) :=
  (∑ v, Multiset.replicate (m v) (standard v)) +
  (∑ i, (Multiset.replicate (a i).toNat (line i true) +
          Multiset.replicate (-(a i)).toNat (line i false)))

theorem costEq (m : V → ℕ) (a : I → ℤ) :
    (prepare m a).card = baseCost m a := by
  simp only [prepare,Multiset.card_add,Multiset.card_sum,Multiset.card_replicate,
    Int.toNat_add_toNat_neg_eq_natAbs,baseCost,cost]

variable [DecidableEq V] [DecidableEq I]

def writes (u : Multiset (Atom V I)) (m : V → ℕ) (a : I → ℤ) : Prop :=
  (∀ v, u.count (standard v) = m v) ∧ ∀ i, difference u i = a i

omit [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I] in
theorem countAll {α β : Type*} [DecidableEq α] (x : α) (S : Finset β)
    (f : β → Multiset α) :
    (∑ i ∈ S, f i).count x = ∑ i ∈ S, (f i).count x :=
  map_sum (Multiset.countAddMonoidHom x) _ _

theorem writePrepared (m : V → ℕ) (a : I → ℤ) : writes (prepare m a) m a := by
  constructor
  · intro v
    unfold prepare
    rw [Multiset.count_add,countAll,countAll]
    simp [Multiset.count_replicate]
  · intro i
    unfold difference prepare
    rw [Multiset.count_add,countAll,countAll,Multiset.count_add,countAll,countAll]
    simp [Multiset.count_replicate]
    omega

omit [Fintype V] [Fintype I] in
theorem extra (m : V → ℕ) (a : I → ℤ) {u : Multiset (Atom V I)}
    (hu : writes u m a) (i : I) :
    writes (line i true ::ₘ line i false ::ₘ u) m a := by
  constructor
  · intro v
    simp [hu.1]
  · intro j
    simp [lineCount,hu.2]

theorem extend (m : V → ℕ) (a : I → ℤ) (i : I) (d : ℕ) :
    ∃ u : Multiset (Atom V I), u.card = baseCost m a + 2*d ∧ writes u m a := by
  induction d with
  | zero => exact ⟨_,by rw [costEq,mul_zero,add_zero],writePrepared m a⟩
  | succ d ih =>
    obtain ⟨u,hu,hw⟩ := ih
    refine ⟨_,?_,extra m a hw i⟩
    rw [Multiset.card_cons,Multiset.card_cons,hu]
    omega

theorem extendTo (m : V → ℕ) (a : I → ℤ) (i : I) {n : ℕ} (h : baseCost m a ≤ n)
    (hp : baseCost m a % 2 = n % 2) :
    ∃ u : Multiset (Atom V I), u.card = n ∧ writes u m a := by
  obtain ⟨u,hu,hw⟩ := extend m a i ((n-baseCost m a)/2)
  exact ⟨u,by omega,hw⟩

variable {G : Type*} [Group G]

omit [Fintype I] in
theorem visibleAt (χ : I → Binary G) (u : Multiset (Atom V I)) (g : G) :
    (∑ v, (u.count (standard v) : ℤ)) + (u.map (measure χ g)).sum ≤ (u.card : ℤ) := by
  induction u using Multiset.induction_on with
  | empty => simp
  | cons x u ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons]
    cases x with
    | standard v =>
      simp only [measure,Multiset.count_cons,Atom.standard.injEq,Nat.cast_add,
        Nat.cast_ite,Nat.cast_one,Nat.cast_zero,Finset.sum_add_distrib,
        Fintype.sum_ite_eq',zero_add]
      omega
    | line i b =>
      have h := (χ i).choices g
      cases b <;> simp [measure] <;> omega

theorem testCost (χ : I → Binary G) {u : Multiset (Atom V I)} {m : V → ℕ} {a : I → ℤ}
    (hw : writes u m a) (g : G) :
    ((∑ v, m v : ℕ) : ℤ) + response χ a g ≤ (u.card : ℤ) := by
  have h := visibleAt χ u g
  rw [← readCounts] at h
  simp only [hw.1,hw.2] at h
  rw [Nat.cast_sum]
  exact h

theorem optimal {χ : I → Binary G} (hf : FreeSigns χ)
    {u : Multiset (Atom V I)} {m : V → ℕ} {a : I → ℤ}
    (hw : writes u m a) : baseCost m a ≤ u.card := by
  obtain ⟨g,hg⟩ := direct hf a
  have t := testCost χ hw g
  rw [hg] at t
  unfold baseCost
  omega

end SixRows
