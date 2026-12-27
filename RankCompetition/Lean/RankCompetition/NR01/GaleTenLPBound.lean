module

public import RankCompetition.NR01.GaleTenLPFields
public import RankCompetition.NR01.GaleTenLPPrice

/-!
# An integer dual bound for three hidden vertices
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Odd.Ten.Verify.Triples

open Nine (code)
open Gale.Bits
set_option maxHeartbeats 1100000

variable {n j t m d : ℕ} {f : ℕ → ℕ} {ids ink ns : List ℕ} {es : List Charge}
    {X Y Z : Face} {A : Family}

private theorem all_lit {α : Type} {xs : List α} {g : α → ℕ}
    (h : hit t (allBit xs g m)) : hit t m := by
  induction xs with
  | nil => exact h
  | cons _ _ ih => exact ih (hit_both.mp h).2

private theorem active_field (n u l : ℕ) (f : ℕ → ℕ) :
    fires (dots n) f u l &&& dots n = fires (dots n) f u l := by
  apply Nat.eq_of_testBit_eq
  intro t
  apply Bool.eq_iff_iff.mpr
  rw [Nat.testBit_and,Bool.and_eq_true]
  refine and_iff_left_of_imp ?_
  intro h
  change hit t (dots n)
  change hit t (fires (dots n) f u l) at h
  rw [fires] at h
  split at h
  · split at h
    · exact all_lit h
    exact all_lit (Forty.Check.hit_diff.mp h).1
  exact (unhit_zero h).elim

private theorem fire_bound (n u l : ℕ) (f : ℕ → ℕ) :
    ∀ j < n, get 32 (fires (dots n) f u l) j ≤ 1 := by
  intro j hj
  apply get_mask hj (by decide)
  rw [mul_one,active_field]

private theorem fee_bound {e : Charge} (he : e ∈ ids.map (build (dots n) f ink)) :
    ∀ j < n, get 32 e.val j ≤ 15 := by
  obtain ⟨id,_,rfl⟩ := List.mem_map.mp he
  intro i hi
  apply get_mask hi (by decide)
  simp only [build,tag]
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [Nat.testBit_and]
  cases (dots n * 15).testBit k <;> simp

private theorem fee_pos {e : Charge} (he : e ∈ ids.map (build (dots n) f ink)) (hj : j < n)
    (h : 0 < get 32 e.val j) : hit (32*j) (fires (dots n) f e.u e.l) := by
  obtain ⟨id,_,rfl⟩ := List.mem_map.mp he
  let u := id % 1024
  let l := (id >>> 10) % 1024
  let z := fires (dots n) f u l
  change hit (32*j) z
  have hz : 0 < get 32 (z*15) j := by
    simp only [build,get_and] at h
    exact lt_of_lt_of_le h Nat.and_le_right
  rw [mul_comm,get_const_mul hj (fire_bound n u l f) (by decide)] at hz
  have hle := fire_bound n u l f j hj
  have he : get 32 z j = 1 := by unfold z; omega
  rw [hit,← add_zero (32*j),← get_bit (by decide : 0 < 32),he]
  rfl

private theorem pay_at {e : Charge} (he : e ∈ ids.map (build (dots n) f ink))
    (hj : j < n) (x : ℕ) :
    get 32 (pay e x) j = price e.u e.l x e.quad * get 32 e.val j := by
  apply get_const_mul hj (fee_bound he)
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (price_le _ _ _ _)) (by decide)

private theorem ask_at {e : Charge} (he : e ∈ ids.map (build (dots n) f ink)) (hj : j < n) :
    get 32 (ask e) j = demand e.quad * get 32 e.val j := by
  rw [ask,demand]
  split
  · exact get_const_mul hj (fee_bound he) (by decide)
  rw [one_mul]

private theorem take_no_more (ha : Frame A) (hA : A.card = 42)
    (h : Rules39 A {X,Y,Z}) (hf : Represents f (32*j) A) (hj : j < n)
    {e : Charge} (he : e ∈ ids.map (build (dots n) f ink)) :
    get 32 (ask e) j ≤ get 32 (pay e (code X)) j + get 32 (pay e (code Y)) j +
      get 32 (pay e (code Z)) j := by
  rw [ask_at he hj,pay_at he hj,pay_at he hj,pay_at he hj,← add_mul,← add_mul]
  by_cases h0 : get 32 e.val j = 0
  · simp [h0]
  apply Nat.mul_le_mul_right
  have ht := charged ha hA h (dot_lit hj) hf (fee_pos he hj (by omega))
  obtain ⟨id,_,rfl⟩ := List.mem_map.mp he
  exact ht

private theorem combine (es : List Charge) (j : ℕ)
    (h : ∀ e ∈ es, get 32 (ask e) j ≤ get 32 (pay e (code X)) j +
      get 32 (pay e (code Y)) j + get 32 (pay e (code Z)) j) :
    (es.map fun e => get 32 (ask e) j).sum ≤
      (es.map fun e => get 32 (pay e (code X)) j).sum +
      (es.map fun e => get 32 (pay e (code Y)) j).sum +
      (es.map fun e => get 32 (pay e (code Z)) j).sum := by
  induction es with
  | nil => simp
  | cons a es ih =>
    have h₁ := h a List.mem_cons_self
    have h₂ := ih fun e he => h e (List.mem_cons_of_mem _ he)
    simp only [List.map_cons,List.sum_cons]
    omega

private theorem overdrawn (ha : Frame A) (hA : A.card = 42)
    (h : Rules39 A {X,Y,Z}) (hns : ∀ R ∈ A, code R ∈ ns)
    (hf : Represents f (32*j) A) (hj : j < n) (hlen : ids.length ≤ 1024)
    (he : es = ids.map (build (dots n) f ink))
    (hc : hit (32*j) (carries (dots n) f ns es)) : False := by
  have hl : es.length ≤ 1024 := by rw [he,List.length_map]; exact hlen
  have ask_le (e : Charge) (ht : e ∈ es) (i : ℕ) (hi : i < n) :
      get 32 (ask e) i ≤ 30 := by
    rw [he] at ht
    rw [ask_at ht hi]
    exact (Nat.mul_le_mul (show demand e.quad ≤ 2 by unfold demand;split <;> decide)
      (fee_bound ht i hi)).trans (by decide)
  have pay_le (x : ℕ) (e : Charge) (ht : e ∈ es) (i : ℕ) (hi : i < n) :
      get 32 (pay e x) i ≤ 30 := by
    rw [he] at ht
    rw [pay_at ht hi]
    exact (Nat.mul_le_mul (price_le _ _ _ _) (fee_bound ht i hi)).trans (by decide)
  have local_gt (R : Face) (hr : R ∈ ({X,Y,Z} : Family)) :
      3 * (es.map fun e => get 32 (pay e (code R)) j).sum <
      (es.map fun e => get 32 (ask e) j).sum := by
    have hm := h.sub hr
    have hh := (hit_all (dot_lit hj)).mp hc (code R) (hns R hm)
    have hx := (Forty.Check.hit_or.mp hh).resolve_left
      (fun hv => (Forty.Check.hit_diff.mp hv).2 ((hf _ (ha.complete _ hm)).mpr hm))
    have hh' := beats_gt hj
      (fun i hi => (total_at es ask ask_le hl hi).2.trans (by omega))
      (fun i hi => (total_at es (fun e => pay e (code R)) (pay_le _) hl hi).2.trans (by omega))
      hx
    rwa [(total_at es ask ask_le hl hj).1,
      (total_at es (fun e => pay e (code R)) (pay_le _) hl hj).1] at hh'
  have hx := local_gt X (by simp)
  have hy := local_gt Y (by simp)
  have hz := local_gt Z (by simp)
  have bound := combine (X:=X) (Y:=Y) (Z:=Z) es j
    (fun _ hm => take_no_more ha hA h hf hj (he ▸ hm))
  omega

theorem in_reserve {sh : Chunk} {reserve : ℕ}
    (ha : Frame A) (hA : A.card = 42) (h : Rules39 A {X,Y,Z})
    (hns : ∀ R ∈ A, code R ∈ ns)
    (hf : Represents (grab (dots sh.1) sh.2 d) (32*j) A) (hj : j < sh.1)
    (hs : funded sh d ns ink ids reserve) : hit (32*j) reserve := by
  rw [funded,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hs
  have hn : hit (32*j) (dots sh.1) := dot_lit hj
  rw [← hs.2,hit_both,Forty.Check.hit_or] at hn
  exact hn.1.resolve_left (overdrawn ha hA h hns hf hj hs.1 rfl)

end RankCompetition.NR01.Odd.Ten.Verify.Triples
