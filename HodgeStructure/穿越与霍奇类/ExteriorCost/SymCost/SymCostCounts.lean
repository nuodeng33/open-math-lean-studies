import SymCostWeyl

namespace SymCost
open Finset

variable {τ : Type*} {n b t k r q A B : ℕ}

theorem count_swap (l : Finset τ) (f : τ → Vec n) (P : Finset (Fin n)) (v : ℚ) :
    ∑ i ∈ P, occurrences l f i v = ∑ a ∈ l, #(P.filter fun i => f a i = v) := by
  unfold occurrences
  simp_rw [card_eq_sum_ones, sum_filter]
  rw [sum_comm]

theorem count_in_part (s l : Finset τ) (hl : l ⊆ s) (f : τ → Vec n)
    (v w : ℚ) (i : Fin n) (h : ∀ a ∈ l, f a i = v ∨ f a i = w)
    (hw : occurrences s f i w = q) : #l-q ≤ occurrences l f i v := by
  classical
  let A := l.filter (fun a => f a i = v)
  let B := s.filter (fun a => f a i = w)
  have hs : l ⊆ A ∪ B := by
    intro a ha
    rcases h a ha with e | e
    · exact mem_union_left _ (mem_filter.mpr ⟨ha,e⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hl ha,e⟩)
  have ha : #l ≤ #A + #B := (card_le_card hs).trans (card_union_le _ _)
  change #B = q at hw
  change _ ≤ #A
  omega

theorem block_count (s l : Finset τ) (hl : l ⊆ s) (f : τ → Vec n)
    (P : Finset (Fin n)) (v w : ℚ)
    (h : ∀ a ∈ l, ∀ i, f a i = v ∨ f a i = w)
    (hv : ∀ a ∈ l, #(fibre (f a) v) ≤ t)
    (hw : ∀ i ∈ P, occurrences s f i w = q) : #P*(#l-q) ≤ t*#l := by
  have lower := sum_le_sum (fun (i : Fin n) (hi : i ∈ P) =>
    count_in_part s l hl f v w i (fun a ha => h a ha i) (hw i hi))
  rw [sum_const,smul_eq_mul,count_swap] at lower
  have hh (a : τ) (ha : a ∈ l) : #(P.filter (fun i => f a i = v)) ≤ t := by
    apply le_trans _ (hv a ha)
    exact card_le_card (filter_subset_filter _ (subset_univ P))
  have upper := sum_le_sum hh
  rw [sum_const,smul_eq_mul,Nat.mul_comm] at upper
  exact lower.trans upper

def WeylWitness (P : Finset (Fin n)) (b r k : ℕ) : Prop :=
  ∃ (u : ℕ) (f : Fin u → Vec n), u ≤ k ∧
    (∀ a, WeylRow b (f a)) ∧
    ∀ i, mass univ f i = if i ∈ P then (r : ℚ) else -(r : ℚ)

theorem whole_tally {P : Finset (Fin n)}
    (ht : Threshold n t b) (ha : #P = A+t) (hb : #Pᶜ = B+t)
    (hp : P.Nonempty) (hw : WeylWitness P b r k) :
    ∃ q, RectCap.tally A B t r q ∧ r+2*q ≤ k := by
  obtain ⟨u,f,hk,hf,he⟩ := hw
  let s : Finset (Fin u) := univ
  have hs (a : Fin u) (_ : a ∈ s) := (hf a).1
  obtain ⟨j,hj⟩ := hp
  let q := occurrences s f j (-1)
  have hq : #s = r+2*q := hits s f hs j (by simpa [hj] using he j)
  let l := s.filter (fun a => #(fibre (f a) 1) ≤ t)
  let g := s.filter (fun a => ¬ #(fibre (f a) 1) ≤ t)
  have hlg : #l+#g = #s := card_filter_add_card_filter_not _
  have hl (a : Fin u) (h : a ∈ l) : #(fibre (f a) 1) ≤ t := (mem_filter.mp h).2
  have hg (a : Fin u) (h : a ∈ g) : #(fibre (f a) (-1)) ≤ t :=
    (binary_small (hf a) ht).resolve_left (mem_filter.mp h).2
  have hp (i : Fin n) (hi : i ∈ P) : occurrences s f i (-1) = q := by
    have hu := hits (r := r) s f hs i (by simpa [hi] using he i)
    omega
  have hn (i : Fin n) (hi : i ∈ Pᶜ) : occurrences s f i 1 = q :=
    misses s f hs hq i (by simpa [mem_compl.mp hi] using he i)
  refine ⟨q,⟨#l,#g,hlg.trans hq,?_,?_⟩,?_⟩
  · rw [← ha]
    exact block_count s l (filter_subset _ _) f P 1 (-1)
      (fun a _ => (hf a).1) hl hp
  · rw [← hb]
    exact block_count s g (filter_subset _ _) f Pᶜ (-1) 1
      (fun a _ i => ((hf a).1 i).symm) hg hn
  · simpa only [← hq,s,card_univ,Fintype.card_fin] using hk

theorem to_boxes {P : Finset (Fin n)} (ht : Threshold n t b) (ha : #P = A+t)
    (hb : #Pᶜ = B+t) (hA : 0<A) (hB : 0<B) (hw : WeylWitness P b r k) :
    ∃ q, RectCap.balance A B t r q ∧ r+2*q ≤ k := by
  obtain ⟨u,hu,hk⟩ := whole_tally ht ha hb (card_pos.mp (by omega)) hw
  exact ⟨u,(RectCap.exactTest _ _ _ _ _ hA hB).mp hu,hk⟩

theorem ten_two {P : Finset (Fin 10)} (hp : #P = 5) (hb : b ≤ 119)
    (hw : WeylWitness P b r k) : RectCap.price r ≤ k := by
  have ht : Threshold 10 2 b := by
    exact ⟨lt_of_le_of_lt hb (by decide),fun _ =>
      lt_of_le_of_lt (Nat.mul_le_mul_left _ hb) (by decide)⟩
  have hn : #Pᶜ = 5 := by rw [card_compl,Fintype.card_fin,hp]
  apply (RectCap.lowest_ten r k).mp
  exact whole_tally (A:=3) (B:=3) ht hp hn (card_pos.mp (by omega)) hw

theorem ten_one {P : Finset (Fin 10)} (hp : #P = 5) (hb : b ≤ 44)
    (hw : WeylWitness P b r k) : r+8*((r+1)/2) ≤ k := by
  have ht : Threshold 10 1 b :=
    ⟨lt_of_le_of_lt hb (by decide),fun _ =>
      lt_of_le_of_lt (Nat.mul_le_mul_left _ hb) (by decide)⟩
  have hn : #Pᶜ = 5 := by rw [card_compl,Fintype.card_fin,hp]
  obtain ⟨q,hq,hk⟩ := to_boxes (A:=4) (B:=4) ht hp hn (by decide) (by decide) hw
  unfold RectCap.balance at hq
  omega

end SymCost
