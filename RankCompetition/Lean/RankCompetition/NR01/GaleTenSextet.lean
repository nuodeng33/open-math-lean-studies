module

public import RankCompetition.NR01.GaleTenMaskLogic

/-!
# Reconstructing the active sets and a visible direction
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Ten.Forty.Check

open Nine Verify CapGeometry
set_option exponentiation.threshold 1100

abbrev Small := Finset (Fin 9)
abbrev SmallFamily := Finset Small

structure Describes (a : Scan) (P Q : SmallFamily) : Prop where
  old : ∀ X : Small, hit (code X) a.old ↔ X ∈ P
  cut : ∀ X : Small, hit (code X) a.removed ↔ X ∈ Q
  zero : ∀ X : Small, hit (code X) a.none ↔ (hits Q X).card = 0
  one : ∀ X : Small, hit (code X) a.one ↔ (hits Q X).card = 1

private theorem start : Describes initial ∅ ∅ := by
  constructor
  · simp [initial,hit]
  · simp [initial,hit]
  · intro X
    have ht : code X < 512 := code_lt X
    change ((2^512-1 : ℕ).testBit (code X) = true) ↔ _
    rw [Nat.testBit_two_pow_sub_one,decide_eq_true ht]
    simp [hits]
  simp [initial,hit,hits]

variable {a : Scan} {P Q : SmallFamily}

private theorem keep (h : Describes a P Q) (S : Small) :
    Describes (takeCell a (code S) false) (insert S P) Q := by
  refine ⟨?_,h.cut,h.zero,h.one⟩
  intro X
  change hit (code X) (a.old ||| (1 <<< code S)) ↔ _
  rw [hit_or,h.old,hit_single,mem_insert,or_comm]

private theorem tally {S : Small} (hs : S ∉ Q) (X : Small) :
    (hits (insert S Q) X).card = if X ⊆ S then (hits Q X).card + 1 else (hits Q X).card := by
  by_cases h : X ⊆ S <;> simp [hits,filter_insert,h,hs]

private theorem cut (h : Describes a P Q) (S : Small) :
    Describes (takeCell a (code S) true) P (insert S Q) := by
  by_cases hs : S ∈ Q
  · have hx : a.removed.testBit (code S) = true := (h.cut S).mpr hs
    simpa [takeCell,hx,insert_eq_of_mem hs] using h
  have hx : ¬ a.removed.testBit (code S) = true := mt (h.cut S).mp hs
  rw [takeCell,ite_eq_left rfl,ite_eq_right hx]
  constructor
  · exact h.old
  · intro X
    change hit (code X) (a.removed ||| (1 <<< code S)) ↔ _
    rw [hit_or,h.cut,hit_single,mem_insert,or_comm]
  · intro X
    change hit (code X) (minus a.none (subsets (code S))) ↔ _
    rw [hit_diff,h.zero,hit_subsets (by decide),tally hs]
    by_cases hi : X ⊆ S <;> simp [hi]
  intro X
  change hit (code X) (minus a.one (subsets (code S)) ||| (a.none &&& subsets (code S))) ↔ _
  rw [hit_or,hit_diff,hit_and,h.zero,h.one,hit_subsets (by decide),tally hs]
  by_cases hi : X ⊆ S <;> simp [hi]

def part (p w : ℕ) (b : Bool) (s : List ℕ) : SmallFamily :=
  (univ.filter fun i : Fin 30 => i.val ∈ s ∧ w.testBit i.val = b).image (maskCell p)

private theorem cons (p w : ℕ) (b : Bool) {s : List ℕ} {i : ℕ} (hi : i < 30) :
    part p w b (i :: s) = if w.testBit i = b then insert (maskCell p ⟨i,hi⟩) (part p w b s)
      else part p w b s := by
  have he : (univ.filter fun j : Fin 30 => j.val ∈ i :: s ∧ w.testBit j.val = b) =
      if w.testBit i = b then insert ⟨i,hi⟩ (univ.filter fun j : Fin 30 =>
        j.val ∈ s ∧ w.testBit j.val = b) else (univ.filter fun j : Fin 30 =>
        j.val ∈ s ∧ w.testBit j.val = b) := by
    ext j
    by_cases hj : j.val = i
    · have hji : j = ⟨i,hi⟩ := Fin.ext hj
      by_cases hb : w.testBit i = b <;> simp [hji,hb]
    have hji : j ≠ ⟨i,hi⟩ := fun e => hj (congrArg Fin.val e)
    by_cases hb : w.testBit i = b <;> simp [hb,hj,hji]
  unfold part
  rw [he]
  split <;> simp

private theorem progress (p w : ℕ) {s : List ℕ} (h : ∀ i ∈ s, i < 30) :
    Describes (scan p w s) (part p w false s) (part p w true s) := by
  induction s with
  | nil => simpa [scan,part] using start
  | cons i s ih =>
    have hi := h i (by simp)
    have ha := ih (fun j hj => h j (by simp [hj]))
    rw [cons _ _ _ hi,cons _ _ _ hi]
    change Describes (takeCell (scan p w s) (core p i) (w.testBit i)) _ _
    rw [core_eq p ⟨i,hi⟩]
    cases he : w.testBit i
    · simpa using keep ha (maskCell p ⟨i,hi⟩)
    simpa using cut ha (maskCell p ⟨i,hi⟩)

theorem scanned (p w : ℕ) :
    Describes (scan p w (List.range 30)) (maskRest p w) (maskPart p w) := by
  have h := progress p w (s:=List.range 30) (fun _ hi => List.mem_range.mp hi)
  simpa [part,maskRest,maskPart] using h

def Names (G : ℕ) (A : Family) : Prop := ∀ X : Face, hit (code X) G ↔ X ∈ A

private theorem seen {p w : ℕ} {X : Face} (h : X.card = 5) :
    hit (code X) (cells p w) ↔ X ∈ maskSets p w := by
  rw [cells,hit_and,hit_fives,and_iff_left h]
  have hs := scanned p w
  by_cases hn : Fin.last 9 ∈ X
  · obtain ⟨R,rfl⟩ := as_front hn
    rw [front,card_insert_of_notMem (last_out _),card_image_of_injective _
      (Fin.castSucc_injective 9)] at h
    have hr : R.card = 4 := by omega
    rw [new_mem,mem_rim,and_iff_right hr,← hs.one,code_front]
    rw [hit_or,hit,hit,hit,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft]
    simp
  let R : Small := univ.filter fun i : Fin 9 => i.castSucc ∈ X
  have hx : R.image Fin.castSucc = X := by
    ext i
    cases i using Fin.lastCases with
    | last => exact iff_of_false (last_out R) hn
    | cast j =>
      rw [(Fin.castSucc_injective 9).mem_finset_image]
      simp [R]
  rw [← hx,old_mem,← hs.old,code_cast]
  have hr : code R < 512 := code_lt R
  rw [hit_or,hit,hit,hit,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft]
  simp [hr,not_le.mpr hr]

theorem cell_names {p w : ℕ} (h : ∀ X ∈ maskSets p w, X.card = 5) :
    Names (cells p w) (maskSets p w) := by
  intro X
  by_cases hc : X.card = 5
  · exact seen hc
  rw [cells,hit_and,hit_fives]
  exact iff_of_false (fun t => hc t.2) (fun t => hc (h _ t))

end RankCompetition.NR01.Odd.Ten.Forty.Check

namespace RankCompetition.NR01.Odd.Ten.Forty.Check

open Nine Verify
set_option maxHeartbeats 1000000

def cell (v i : ℕ) := face (atSlot v i)

theorem cell_code (v i : ℕ) : code (cell v i) = atSlot v i :=
  code_face (Nat.mod_lt _ (by decide))

variable {A : Family} {x y a b c e f g : Face} {G v : ℕ} {u : Face → Fin 40}

private theorem marked_iff (hn : Names G A) :
    marked G (code x) (code y) (code a) ↔ a ∈ A \ {x,y} := by
  simp only [marked,Bool.and_eq_true,bne_iff_ne,ne_eq,code_inj.eq_iff,mem_sdiff,mem_insert,mem_singleton]
  change (hit (code a) G ∧ _) ∧ _ ↔ _
  rw [hn a]
  tauto

theorem away_iff : away (code a) (code b) ↔ ¬adj a b := by
  rw [away,bne_iff_ne,← code_and,mass_code]
  rfl

theorem clear_iff : clear (code x) (code y) (code a) ↔ ¬Close {x,y} a := by
  simp [clear,away_iff,Close]

theorem remote_iff :
    remote (code x) (code y) (code a) (code b) ↔
    ¬adj a b ∧ (¬Close {x,y} a ∨ ¬Close {x,y} b) := by
  simp [remote,away_iff,clear_iff]

theorem simple_spec (hn : Names G A)
    (h : simple G (code a) (code b) (code c)) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ (a ∪ b ∪ c).card = 6 ∧
      block A (a ∪ b ∪ c) = {a,b,c} := by
  simp only [simple,Bool.and_eq_true,bne_iff_ne,ne_eq,code_inj.eq_iff,beq_iff_eq,
    ← union_code,mass_code] at h
  obtain ⟨⟨⟨⟨hab,hac⟩,hbc⟩,hu⟩,he⟩ := h
  refine ⟨hab,hac,hbc,hu,?_⟩
  ext R
  have hh : hit (code R) (G &&& subsets (code (a ∪ b ∪ c))) ↔
      hit (code R) ((1 <<< code a) ||| (1 <<< code b) ||| (1 <<< code c)) := by rw [he]
  rw [hit_and,hn _,hit_subsets (by decide),hit_or,hit_or,hit_single,hit_single,hit_single] at hh
  simpa [block,or_assoc] using hh

theorem single_arrow {k : Label} (h : a \ b = {k}) : arrow a k b := by
  have hk : k ∈ a \ b := by rw [h]; simp
  have hm := mem_sdiff.mp hk
  refine ⟨hm.1,hm.2,?_⟩
  intro i hi
  obtain ⟨hki,ha⟩ := mem_erase.mp hi
  by_contra hn
  have ht := mem_sdiff.mpr ⟨ha,hn⟩
  exact hki (mem_singleton.mp (h ▸ ht))

private theorem direct_spec (h : direct (code a) (code b) (code c) (code e) (code f) (code g)) :
    ∃ k, arrow a k e ∧ arrow b k f ∧ arrow c k g := by
  simp only [direct,Bool.and_eq_true,beq_iff_eq,← diff_code,mass_code,code_inj.eq_iff] at h
  obtain ⟨⟨he,hf⟩,hg⟩ := h
  obtain ⟨k,hk⟩ := card_eq_one.mp he
  exact ⟨k,single_arrow hk,single_arrow (hf.trans hk),single_arrow (hg.trans hk)⟩

private theorem near_bound {U : Face} {d : Bool} (hc : block A U = {a,b,c})
    (h : condition (code x) (code y) (code a) (code b) (code c) d) :
    ({x,y} ∩ near A U : Family).card ≤ 1 ∧
      (Close {x,y} a → d) ∧ ¬Close {x,y} b ∧ ¬Close {x,y} c := by
  simp only [condition,Bool.and_eq_true,Bool.or_eq_true,away_iff,clear_iff] at h
  obtain ⟨⟨hb,hc'⟩,ha⟩ := h
  have only (z : Face) (hz : z ∈ ({x,y} : Family)) (ht : z ∈ near A U) : adj a z := by
    obtain ⟨_,r,hr,he⟩ := mem_filter.mp ht
    rw [hc,mem_insert,mem_insert,mem_singleton] at hr
    rcases hr with rfl|rfl|rfl
    · exact he
    · exact False.elim (hb ⟨z,hz,he⟩)
    exact False.elim (hc' ⟨z,hz,he⟩)
  have hxy : ¬adj a x ∨ ¬adj a y := by
    rcases ha with h|h
    · exact Or.inl fun hx => h ⟨x,by simp,hx⟩
    exact h.2
  refine ⟨?_,fun hA => (ha.resolve_left (not_not.mpr hA)).1,hb,hc'⟩
  apply card_le_one.mpr
  intro z hz t ht
  obtain ⟨hza,hzb⟩ := mem_inter.mp hz
  obtain ⟨hta,htb⟩ := mem_inter.mp ht
  have hz' := only z hza hzb
  have ht' := only t hta htb
  simp only [mem_insert,mem_singleton] at hza hta
  rcases hza with rfl|rfl <;> rcases hta with rfl|rfl <;> tauto

structure Direction (A H : Family) (u : Face → Fin 40) (v : ℕ) where
  U : Face
  k : Label
  data : Local A H u U
  size : (block A U).card = 3
  centers : block A U = {cell v 0,cell v 1,cell v 2}
  distinct : cell v 0 ≠ cell v 1 ∧ cell v 0 ≠ cell v 2 ∧ cell v 1 ≠ cell v 2
  visible : Visible A H U k
  axis : ∀ i < 3, arrow (cell v i) k (cell v (i+3))
  marked : ∀ i < 6, cell v i ∈ A \ H
  first : Close H (cell v 0) → hot v
  second : ¬Close H (cell v 1)
  third : ¬Close H (cell v 2)

theorem direction (hn : Names G A) (E : Evidence A {x,y} u)
    (h : good G (code x) (code y) v) : Nonempty (Direction A {x,y} u v) := by
  simp only [good,← cell_code,Bool.and_eq_true,marked_iff hn] at h
  obtain ⟨⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,⟨⟨he,hf⟩,hg⟩⟩,hs⟩,hd⟩,ho⟩ := h
  let U := cell v 0 ∪ cell v 1 ∪ cell v 2
  obtain ⟨hab,hac,hbc,hu,hC⟩ := simple_spec hn hs
  obtain ⟨hN,h₁,h₂,h₃⟩ := near_bound hC ho
  obtain ⟨k,hae,hbf,hcg⟩ := direct_spec hd
  have size : (block A U).card = 3 := by
    rw [hC,card_insert_of_notMem (by simp [hab,hac]),
      card_insert_of_notMem (by simp [hbc]),card_singleton]
  have disj : Disjoint ({x,y} : Family) (block A U) := by
    rw [hC,disjoint_left]
    intro X hm hx
    rw [mem_insert,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · exact (mem_sdiff.mp ha).2 hm
    · exact (mem_sdiff.mp hb).2 hm
    exact (mem_sdiff.mp hc).2 hm
  obtain ⟨L⟩ := E.local_data U hu size disj hN
  have hmark (i : ℕ) (hi : i < 6) : cell v i ∈ A \ {x,y} := by
    interval_cases i <;> assumption
  have haxis (i : ℕ) (hi : i < 3) : arrow (cell v i) k (cell v (i+3)) := by
    interval_cases i <;> assumption
  have index (R : Face) (hR : R ∈ block A U) : ∃ i < 3, R = cell v i := by
    rw [hC,mem_insert,mem_insert,mem_singleton] at hR
    rcases hR with h'|h'|h'
    · exact ⟨0,by decide,h'⟩
    · exact ⟨1,by decide,h'⟩
    exact ⟨2,by decide,h'⟩
  refine ⟨⟨U,k,L,size,hC,⟨hab,hac,hbc⟩,⟨?_,?_⟩,haxis,hmark,h₁,h₂,h₃⟩⟩
  · refine mem_filter.mpr ⟨mem_union.mpr (Or.inl (mem_union.mpr (Or.inl hae.1))),?_⟩
    intro R hR
    obtain ⟨i,hi,rfl⟩ := index R hR
    exact (haxis i hi).1
  intro R hR S hS hs
  obtain ⟨i,hi,rfl⟩ := index R hR
  obtain ⟨hm,hout⟩ := mem_sdiff.mp (hmark (i+3) (by omega))
  have heq := E.unique _ (mem_filter.mp hR).1 k S hS _ hm hs (haxis i hi)
  exact heq.symm ▸ hout

end RankCompetition.NR01.Odd.Ten.Forty.Check
