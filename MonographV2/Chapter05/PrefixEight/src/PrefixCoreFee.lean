import PrefixCoreList
import PrefixFiniteDP

open MultiplicationBudget.KhanBounds MultiplicationBudget.KhanSieve
open MultiplicationBudget.ReverseBounds

set_option maxHeartbeats 1600000

namespace MF25.PrefixFreedom.Screen

variable {D : Finset ℕ} {s : Node} {a b z k K d : ℕ}

lemma Describes.above_eq (hs : Describes s D) (z : ℕ) : above z s.ds = rank D z := by
  rw [desc_above hs.desc,hs.same]
  rfl

lemma Describes.head_eq (hs : Describes s D) : s.ds.headD 0 = top D := by
  apply le_antisymm
  · cases he : s.ds with
    | nil => exact Nat.zero_le _
    | cons x xs => exact Finset.le_sup (f:=id) (hs.mem.mp (by rw [he];exact List.mem_cons_self))
  · exact Finset.sup_le fun _ h => desc_head hs.desc (hs.mem.mpr h)

lemma Describes.no_bit (hs : Describes s D) (hn : d ∉ D) :
    s.bits.testBit d = false := Bool.eq_false_iff.mpr (fun h => hn ((hs.bit d).mp h))

lemma Describes.shape (hs : Describes s D) {x y u v w : ℕ} {tail : List ℕ}
    (he : s.ds = x::y::u::v::w::tail) : Shape D ⟨x,y,u,v⟩ := by
  have hd : Desc (x::y::u::v::w::tail) := he ▸ hs.desc
  have hx : y < x := desc_lt hd List.mem_cons_self
  have hy : u < y := desc_lt (desc_tail hd) List.mem_cons_self
  have hu : v < u := desc_lt (desc_tail (desc_tail hd)) List.mem_cons_self
  have hv : w < v := desc_lt (desc_tail (desc_tail (desc_tail hd))) List.mem_cons_self
  constructor
  · exact hs.mem.mp (by rw [he]; simp)
  · exact hs.mem.mp (by rw [he]; simp)
  · exact hs.mem.mp (by rw [he]; simp)
  · exact hs.mem.mp (by rw [he]; simp)
  · rw [← hs.above_eq,he];simp [above]
  · rw [← hs.above_eq,he];simp [above,hx]
  · rw [← hs.above_eq,he];simp [above,hy,hy.trans hx]
  · rw [← hs.above_eq,he];simp [above,hu,hu.trans hy,(hu.trans hy).trans hx]
  · exact Nat.zero_lt_of_lt hv

lemma Describes.limit_le (hs : Describes s D) (ok : Choice D a b z)
    (hr : RepeatBound D a b z) : z ≤ limit s.ds a b := by
  generalize he : s.ds = xs
  match xs with
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] => exact ok.le
  | x::y::u::v::w::tail =>
    rw [limit]
    split
    next h =>
      simp only [Bool.and_eq_true,beq_iff_eq] at h
      exact hr ⟨x,y,u,v⟩ (hs.shape he) h.1.1 h.1.2 h.2
    exact ok.le

lemma Describes.gap_le (hs : Describes s D) (hd : D.card = k+2)
    (hz : z ≤ d) (hf : d ∉ D) :
    3*k+2-(d+above d s.ds) ≤ fee D k a b z := by
  rw [hs.above_eq]
  have decomp := Finset.card_sdiff_add_card_inter (Finset.range d) D
  have inter : Finset.range d ∩ D = firstRows D d := by
    ext j
    simp only [Finset.mem_inter,Finset.mem_range,firstRows,Finset.mem_filter]
    constructor
    · exact fun h => ⟨h.2,h.1.le⟩
    · rintro ⟨hj,hle⟩
      exact ⟨lt_of_le_of_ne hle (fun he => hf (he ▸ hj)),hj⟩
  rw [inter,Finset.card_range] at decomp
  have sub : gaps D a b z ⊆ Finset.range d \ D := by
    intro j hj
    have H := Finset.mem_sdiff.mp hj
    have le := Finset.mem_range.mp H.1
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_range.mpr ?_,H.2⟩
    unfold cutoff at le
    split at le <;> omega
  have card := Finset.card_le_card sub
  have splitD := rank_split D d
  unfold fee
  omega

lemma Describes.extra_le (hs : Describes s D) (hd : D.card = k+2) (ok : Choice D a b z)
    (sum : z = a+b)
    (extra : (decide (s.ds.headD 0 + 1 < z) && !s.bits.testBit (a-1) && !s.bits.testBit (b-1)) = true) :
    3*k+2+1-(z+above z s.ds) ≤ fee D k a b z := by
  simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',Bool.eq_false_iff] at extra
  have hlt : ∀ x ∈ D, x+1 < z := by
    intro x hx
    have le := desc_head hs.desc (hs.mem.mpr hx)
    omega
  have sub : D ⊆ Finset.range (z-1) := fun x hx =>
    Finset.mem_range.mpr (by have := hlt x hx;omega)
  have card : (gaps D a b z).card+D.card = z-1 := by
    rw [gaps,cutoff,ite_eq_left ⟨sum,fun h => extra.1.2 ((hs.bit _).mpr h),fun h => extra.2 ((hs.bit _).mpr h),hlt⟩,Finset.card_sdiff_add_card_eq_card sub,
      Finset.card_range]
  have hz := ok.pos
  unfold fee
  omega

lemma Describes.price_bound (hs : Describes s D) (hz : z ≤ d) (a b : ℕ) :
    price s.bits a b d s.ds ≤ (forced D a b z).card := by
  apply (price_le hs a b d).trans
  apply Finset.card_le_card
  intro j hj
  obtain ⟨hj,hp,hb,hlt,hn⟩ := Finset.mem_filter.mp hj
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hj,hp,hb⟩,hz.trans_lt hlt,hn⟩

lemma Describes.repeated_hit (hs : Describes s D) (hd : D.card = k+2)
    {lo N : ℕ} {f : ℕ → ℕ → Bool} (ok : Choice D a b z)
    (lower : lo ≤ z) (upper : z < N) (budget : fee D k a b z ≤ K)
    (pass : repeated s k K a b (rank D a+rank D b) lo f N = true) :
    ∃ c ≤ fee D k a b z, f z c = true := by
  induction N with
  | zero => omega
  | succ w ih =>
    have hzw : z ≤ w := by omega
    rw [repeated,ite_eq_right (by omega : ¬w < lo)] at pass
    by_cases hw : w ∈ D
    · rw [ite_eq_left ((hs.bit w).mpr hw)] at pass
      exact ih (lt_of_le_of_ne hzw (fun he => ok.fresh (he.symm ▸ hw))) pass
    rw [ite_eq_right (fun h => hw ((hs.bit w).mp h))] at pass
    have hgap := hs.gap_le (a:=a) (b:=b) hd hzw hw
    have cost : rank D a + rank D b +
        max (price s.bits a b w s.ds) (price s.bits b a w s.ds) ≤ fee D k a b z :=
      (Nat.add_le_add_left (max_le_max (hs.price_bound hzw a b) (hs.price_bound hzw b a)) _).trans
        (le_max_left ..)
    dsimp only at pass
    rw [ite_eq_right (not_lt_of_ge (hgap.trans budget)),ite_eq_right (not_lt_of_ge (cost.trans budget))] at pass
    rw [Bool.and_eq_true] at pass
    rcases pass with ⟨here,rest⟩
    rcases hzw.eq_or_lt with he|hlt
    · subst w
      exact ⟨_,max_le cost hgap,here⟩
    exact ih hlt rest

theorem Describes.walk_hit (hs : Describes s D) (hd : D.card = k+2)
    {lo hi : ℕ} {f : ℕ → ℕ → ℕ → ℕ → Bool} (ok : Choice D a b z)
    (hr : RepeatBound D a b z) (lower : lo ≤ z) (upper : z ≤ hi)
    (budget : fee D k a b z ≤ K) (pass : walk s k K lo hi f = true) :
    ∃ c ≤ fee D k a b z, f a b z c = true := by
  have hb := (fee_lower D k a b z).trans budget
  have bound : 2*0 + above a s.ds + above b s.ds ≤ K := by
    simpa only [Nat.mul_zero,Nat.zero_add,hs.above_eq] using hb
  unfold walk at pass
  have test := pairs_ok _ hs.desc (hs.mem.mpr ok.left) (hs.mem.mpr ok.right) ok.pos ok.ord bound pass
  rw [Nat.mul_zero,Nat.zero_add,hs.above_eq,hs.above_eq] at test
  dsimp only at test
  rw [ite_eq_right (not_lt_of_ge (lower.trans ok.le))] at test
  by_cases hit : a+b ∈ D
  · rw [ite_eq_left ((hs.bit _).mpr hit)] at test
    exact hs.repeated_hit hd ok lower (Nat.lt_succ_of_le (le_min (hs.limit_le ok hr) upper)) budget test
  rw [ite_eq_right (fun h => hit ((hs.bit _).mp h))] at test
  have eq := ok.matchTop.resolve_right hit
  rw [← eq,ite_eq_right (not_lt_of_ge upper)] at test
  let extra := decide (s.ds.headD 0 + 1 < z) && !s.bits.testBit (a-1) && !s.bits.testBit (b-1)
  have hgap : 3*k+2+(if extra then 1 else 0)-(z+above z s.ds) ≤ fee D k a b z := by
    split
    next h => exact hs.extra_le hd ok eq h
    exact hs.gap_le hd le_rfl ok.fresh
  have cost := max_le (fee_lower D k a b z) hgap
  rw [ite_eq_right (not_lt_of_ge (cost.trans budget))] at test
  exact ⟨_,cost,test⟩

end MF25.PrefixFreedom.Screen
