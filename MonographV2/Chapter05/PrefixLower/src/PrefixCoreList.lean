import PrefixCoreEval
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Basic

namespace MF25.PrefixFreedom.Screen

abbrev Desc (ds : List ℕ) := ds.Pairwise (· > ·)

structure Describes (s : Node) (D : Finset ℕ) : Prop where
  desc : Desc s.ds
  same : s.ds.toFinset = D
  bit : ∀ j, s.bits.testBit j = true ↔ j ∈ D

variable {ds : List ℕ} {D : Finset ℕ} {s : Node} {x a b z k i K L r t : ℕ}

lemma desc_lt (h : Desc (x::ds)) {d : ℕ} (hd : d ∈ ds) : d < x :=
  (List.pairwise_cons.mp h).1 _ hd

lemma desc_tail (h : Desc (x::ds)) : Desc ds := (List.pairwise_cons.mp h).2

lemma desc_fresh (h : Desc (x::ds)) : x ∉ ds.toFinset :=
  fun hmem => (lt_irrefl _) (desc_lt h (List.mem_toFinset.mp hmem))

lemma mem_put : x ∈ put z ds ↔ x = z ∨ x ∈ ds := by
  induction ds with
  | nil => simp [put]
  | cons d ds ih =>
    rw [put]
    split
    · exact List.mem_cons
    · simp only [List.mem_cons,ih]
      exact or_left_comm

lemma desc_put (h : Desc ds) (hz : z ∉ ds) : Desc (put z ds) := by
  induction ds with
  | nil => simp [put,Desc]
  | cons x ds ih =>
    simp only [List.mem_cons,not_or] at hz
    rw [put]
    split
    next hx =>
      refine List.pairwise_cons.mpr ⟨?_,h⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact hx
      exact (desc_lt h ha).trans hx
    next hx =>
      refine List.pairwise_cons.mpr ⟨?_,ih (desc_tail h) hz.2⟩
      intro a ha
      rcases mem_put.mp ha with rfl|ha
      · omega
      exact desc_lt h ha

lemma Describes.mem (hs : Describes s D) : x ∈ s.ds ↔ x ∈ D := by
  rw [← hs.same,List.mem_toFinset]

theorem initial_desc : Describes initial {0,1} := by
  constructor
  · simp [Desc,initial]
  · ext j
    simp [initial,or_comm]
  · intro j
    change (2^2-1 : ℕ).testBit j = true ↔ j ∈ ({0,1} : Finset ℕ)
    simp only [Nat.testBit_two_pow_sub_one,decide_eq_true_eq,Finset.mem_insert,Finset.mem_singleton]
    omega

theorem Describes.push (hs : Describes s D) (hz : z ∉ D) (a c : ℕ) :
    Describes (Screen.push s a z c) (insert z D) := by
  constructor
  · exact desc_put hs.desc (fun h => hz (hs.mem.mp h))
  · ext j
    change j ∈ (put z s.ds).toFinset ↔ j ∈ insert z D
    rw [List.mem_toFinset,mem_put,hs.mem,Finset.mem_insert]
  · intro j
    change (s.bits ||| (1 <<< z)).testBit j = true ↔ j ∈ insert z D
    rw [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow,
      Bool.or_eq_true,decide_eq_true_eq,hs.bit,Finset.mem_insert,eq_comm (a:=z),or_comm]

lemma desc_above (h : Desc ds) (z : ℕ) :
    above z ds = (ds.toFinset.filter (z < ·)).card := by
  induction ds with
  | nil => simp [above]
  | cons x ds ih =>
    rw [above,List.toFinset_cons,Finset.filter_insert]
    by_cases hx : z < x
    · have hn : x ∉ ds.toFinset.filter (z < ·) :=
        fun ha => desc_fresh h (Finset.mem_filter.mp ha).1
      rw [ite_eq_left hx,ite_eq_left hx,Finset.card_insert_of_notMem hn,ih (desc_tail h),Nat.add_comm]
    · have hem : ds.toFinset.filter (z < ·) = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro d hd
        have hh := Finset.mem_filter.mp hd
        exact hx (hh.2.trans (desc_lt h (List.mem_toFinset.mp hh.1)))
      rw [ite_eq_right hx,ite_eq_right hx,hem,Finset.card_empty]

lemma desc_head (h : Desc ds) (ha : a ∈ ds) : a ≤ ds.headD 0 := by
  cases ds with
  | nil => contradiction
  | cons x ds =>
    change a ≤ x
    rcases List.mem_cons.mp ha with rfl|ha
    · exact le_rfl
    exact (desc_lt h ha).le

lemma price_le (hs : Describes s D) (a b z : ℕ) :
    price s.bits a b z s.ds ≤
      (D.filter fun d => 0 < d ∧ d < b ∧ z < a+d ∧ a+d ∉ D).card := by
  let P := fun d : ℕ => 0 < d ∧ d < b ∧ z < a+d ∧ a+d ∉ D
  suffices h : ∀ ys : List ℕ, Desc ys → price s.bits a b z ys ≤ (ys.toFinset.filter P).card by
    have he := h s.ds hs.desc
    rw [hs.same] at he
    exact he
  intro ys h
  induction ys with
  | nil => exact Nat.zero_le _
  | cons x ys ih =>
    have le := ih (desc_tail h)
    rw [price,List.toFinset_cons,Finset.filter_insert]
    split
    · exact Nat.zero_le _
    next hx =>
      split
      next hp =>
        simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',
          Bool.eq_false_iff] at hp
        have ok : P x := ⟨hp.1.2,hp.1.1,by omega,fun hm => hp.2 ((hs.bit _).mpr hm)⟩
        have fresh : x ∉ ys.toFinset.filter P := fun hm => desc_fresh h (Finset.mem_filter.mp hm).1
        rw [ite_eq_left ok,Finset.card_insert_of_notMem fresh]
        omega
      next =>
        split
        · exact le.trans (Finset.card_le_card (Finset.subset_insert ..))
        exact le

lemma column_ok (f : ℕ → ℕ → ℕ → Bool) (h : Desc ds) (hb : b ∈ ds)
    (hp : 0 < b) (bound : i + above b ds ≤ K)
    (pass : column K a i f ds = true) : f a b (i + above b ds) = true := by
  induction ds generalizing i with
  | nil => contradiction
  | cons x ds ih =>
    have hx : b ≤ x := desc_head h hb
    have hi : i ≤ K := by omega
    rw [column,ite_eq_right (by simp [show ¬ K < i by omega,show x ≠ 0 by omega])] at pass
    rw [Bool.and_eq_true] at pass
    rcases pass with ⟨here,rest⟩
    rcases List.mem_cons.mp hb with rfl|hb
    · simpa only [above,lt_self_iff_false,ite_false,Nat.add_zero] using here
    · rw [above,ite_eq_left (desc_lt h hb)] at bound ⊢
      rw [← Nat.add_assoc]
      exact ih (desc_tail h) hb (by omega) rest

lemma pairs_ok (f : ℕ → ℕ → ℕ → Bool) (h : Desc ds)
    (ha : a ∈ ds) (hb : b ∈ ds) (hp : 0 < b) (ho : b ≤ a)
    (bound : 2*i + above a ds + above b ds ≤ K)
    (pass : pairs K i f ds = true) : f a b (2*i + above a ds + above b ds) = true := by
  induction ds generalizing i with
  | nil => contradiction
  | cons x ds ih =>
    have hx : a ≤ x := desc_head h ha
    rw [pairs,ite_eq_right (by simp [show ¬ K < 2*i by omega,show x ≠ 0 by omega])] at pass
    rw [Bool.and_eq_true] at pass
    rcases pass with ⟨here,rest⟩
    rcases List.mem_cons.mp ha with rfl|ha
    · rw [show above a (a::ds) = 0 by simp [above],Nat.add_zero] at bound ⊢
      exact column_ok f h hb hp bound here
    · have ax := desc_lt h ha
      have bx := ho.trans_lt ax
      have hb' : b ∈ ds := (List.mem_cons.mp hb).resolve_left bx.ne
      rw [show above a (x::ds) = 1 + above a ds by simp [above,ax],
        show above b (x::ds) = 1 + above b ds by simp [above,bx]] at bound ⊢
      rw [show 2*i+(1+above a ds)+(1+above b ds) = 2*(i+1)+above a ds+above b ds by omega]
      exact ih (desc_tail h) ha hb' (by omega) rest

lemma old_hit (h : Desc ds) (hr : r ∈ ds) (lo : L ≤ r) (hi : r ≤ K) :
    oldAvailable L K ds = true := by
  induction ds with
  | nil => contradiction
  | cons x ds ih =>
    have hrx : r ≤ x := desc_head h hr
    rw [oldAvailable,ite_eq_right (by omega : ¬ x < L),Bool.or_eq_true]
    rcases List.mem_cons.mp hr with rfl|hr
    · exact Or.inl (decide_eq_true hi)
    exact Or.inr (ih (desc_tail h) hr)

lemma past_ok (h : Desc ds) (hr : r ∈ ds) (lo : L ≤ r)
    (hi : r + i + above r ds ≤ K)
    (pass : past s k a b z L K i ds = true) : stop s k a b z r = true := by
  induction ds generalizing i with
  | nil => contradiction
  | cons x ds ih =>
    have hrx : r ≤ x := desc_head h hr
    rw [past,ite_eq_right (by omega : ¬ x < L)] at pass
    rw [Bool.and_eq_true] at pass
    rcases pass with ⟨here,rest⟩
    rcases List.mem_cons.mp hr with rfl|hr
    · rw [Bool.or_eq_true] at here
      exact here.resolve_left (by simp;omega)
    · rw [above,ite_eq_left (desc_lt h hr)] at hi
      exact ih (desc_tail h) hr (by omega) rest

end MF25.PrefixFreedom.Screen
