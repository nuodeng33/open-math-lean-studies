import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
set_option autoImplicit false
open Finset
namespace ParitySupport

/-! Numerical implications of the geometric block test.  This file
does not prove the Leray filtration test or the algebraic matching theorem. -/

def demand (b r : ℕ) :=
  if r < b then 2*(b-r) else if r = b then 1 else 0

theorem local_bound (b r : ℕ) : b ≤ demand b r + 2*(r/2) := by
  unfold demand
  split_ifs <;> omega

theorem merge (a b c : ℕ) (h : c < a+b) : c / 2 ≤ a / 2 + b / 2 := by omega

theorem cover_cost {ι : Type} [Fintype ι] (b r : ι → ℕ) {d t N : ℕ}
    (he : N % 2 = 0)
    (hs : (∑ i, b i) + 1 = N)
    (hf : (∑ i, demand (b i) (r i)) + 2*t ≤ 2*d) :
    N/2 ≤ d - 2*t + (∑ i, r i / 2) + t := by
  have h := Finset.sum_le_sum (s := (univ : Finset ι))
    (fun i _ => local_bound (b i) (r i))
  rw [sum_add_distrib, ←Finset.mul_sum] at h
  omega

theorem half_remains {n k w t p : ℕ} (he : k % 2 = 0) (hle : k ≤ n)
    (hw : w = n-k) (hm : p+t = (n+w)/2) : p+t-w = k/2 := by omega

variable {ι β : Type} [DecidableEq ι] [Fintype β]

def evenSet (a : ι) (s : Finset ι) :=
  if Even s.card then s else insert a s

theorem even_card (a : ι) {s : Finset ι} (ha : a ∉ s) :
    Even (evenSet a s).card := by
  unfold evenSet
  split
  · assumption
  · rwa [card_insert_of_notMem ha,Nat.even_add_one]

theorem recover (a : ι) {s : Finset ι} (ha : a ∉ s) :
    (evenSet a s).erase a = s := by
  unfold evenSet
  split
  · exact erase_eq_of_notMem ha
  · exact erase_insert ha

theorem has_member (a : ι) {s : Finset ι} (hs : s ≠ ∅) :
    (evenSet a s).Nonempty := by
  unfold evenSet
  split
  · exact Finset.ne_empty_iff_nonempty.mp hs
  · exact insert_nonempty _ _

variable [Fintype ι]

def trials (a : ι) := ((univ.erase a).powerset).erase ∅

theorem is_trial (a : ι) {s : Finset ι} (hs : s ∈ trials a) : s ≠ ∅ ∧ a ∉ s := by
  obtain ⟨hn,hp⟩ := mem_erase.mp hs
  exact ⟨hn, fun h => notMem_erase _ _ (mem_powerset.mp hp h)⟩

theorem trial_card (a : ι) : (trials a).card = 2^(Fintype.card ι-1)-1 := by
  unfold trials
  rw [card_erase_of_mem (by simp),card_powerset,card_erase_of_mem (mem_univ a),card_univ]

/-- Every nonempty even support contributes at least two distinct rows,
and the all-one multidegree contributes one more. -/
theorem count (a : ι) (tags : β → Finset ι) (center : β) (hc : tags center = ∅)
    (h : ∀ K : Finset ι, K.Nonempty → Even K.card →
        ∃ u v : β, u ≠ v ∧ tags u = K ∧ tags v = K) :
    2^Fintype.card ι - 1 ≤ Fintype.card β := by
  classical
  have ex (s : ↥(trials a)) : ∃ f : Bool → β, Function.Injective f ∧
      ∀ t, tags (f t) = evenSet a s.val := by
    have hs := is_trial a s.property
    obtain ⟨u,v,hu,h₁,h₂⟩ := h _ (has_member a hs.1) (even_card a hs.2)
    refine ⟨fun t => if t then u else v,?_,?_⟩
    · intro t r; cases t <;> cases r <;> simp [hu,Ne.symm hu]
    · intro t; cases t <;> simp [h₁,h₂]
  choose f hf hin using ex
  let g (p : ↥(trials a) × Bool) : ↥((univ : Finset β).erase center) :=
    ⟨f p.1 p.2,mem_erase.mpr ⟨by
      intro e
      have he := hin p.1 p.2
      rw [e,hc] at he
      exact (has_member a (is_trial a p.1.property).1).ne_empty he.symm,mem_univ _⟩⟩
  have hg : Function.Injective g := by
    rintro ⟨s,t⟩ ⟨s',t'⟩ hh
    have he : f s t = f s' t' := congrArg Subtype.val hh
    have hk := congrArg tags he
    rw [hin,hin] at hk
    have hm := congrArg (fun K : Finset ι => K.erase a) hk
    simp only [recover a (is_trial a s.property).2, recover a (is_trial a s'.property).2] at hm
    have hs : s = s' := Subtype.ext hm
    subst s'
    exact Prod.ext rfl (hf s he)
  have he := Fintype.card_le_of_injective g hg
  rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_coe,trial_card,Fintype.card_coe,
    card_erase_of_mem (mem_univ center),card_univ] at he
  have hi : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨a⟩
  have hb : 0 < Fintype.card β := Fintype.card_pos_iff.mpr ⟨center⟩
  have hu : 2^Fintype.card ι = 2^(Fintype.card ι-1)*2 := by
    rw [←pow_succ,Nat.sub_add_cancel hi]
  omega

theorem twenty_one (tags : β → Finset (Fin 21)) (center : β) (hc : tags center = ∅)
    (h : ∀ K : Finset (Fin 21), K.Nonempty → Even K.card →
        ∃ u v : β, u ≠ v ∧ tags u = K ∧ tags v = K) :
    2097151 ≤ Fintype.card β := by
  simpa using count 0 tags center hc h

end ParitySupport
