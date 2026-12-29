module

public import RankCompetition.NR01.ContactCap

/-! An open ratio at two neighboring rows requires a witness in a
three-position arc. Each witness accepts at most three oriented requests
in total, and none of the polygon columns can be used as a witness. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Real
open scoped Classical

namespace RankCompetition.NR01.ContactTrace

open RankCompetition.NR01.Odd Odd.Cubic Odd.Gon

variable {n r : ℕ} [NeZero n] {U : Fin n → Fin r → ℝ} {v : Fin r → ℝ}
  {e a b : Fin n} {k l : Fin r}

def go (s : Fin n) (d : Bool) := if d then s+1 else s-1

def request (U : Fin n → Fin r → ℝ) (s : Fin n) (d : Bool) (k : Fin r) :=
  let a := go s d
  let b := go a d
  U s k = 0 ∧ 0 < U a k ∧ radius n * U a k < U b k ∧
    U b k < (radius n + 1) * U a k

def signal (U : Fin n → Fin r → ℝ) (v : Fin r → ℝ) (a : Fin n) (k : Fin r) :=
  0 < U a k ∧ 0 < v k ∧ ∀ l, 0 < U a l → 0 < v l → l = k

def charge (U : Fin n → Fin r → ℝ) (v : Fin r → ℝ) (s : Fin n) (d : Bool) : Prop :=
  ∃ k, request U s d k ∧ signal U v (go s d) k ∧ signal U v (go (go s d) d) k

def reading (U : Fin n → Fin r → ℝ) (v : Fin r → ℝ) (i : Fin n) :=
  ∑ k, U i k * v k

variable {d : Bool}

omit [NeZero n] in
theorem signal.equal (h : signal U v e k) (h' : signal U v e l) : k = l :=
  h'.2.2 _ h.1 h.2.1

omit [NeZero n] in
theorem signal.read (hu : ∀ i k, 0 ≤ U i k) (hv : ∀ k, 0 ≤ v k)
    (h : signal U v a k) : reading U v a = U a k * v k := by
  apply sum_eq_single_of_mem k (mem_univ _)
  intro l _ hl
  by_contra he
  obtain ⟨hl₁,hl₂⟩ := mul_ne_zero_iff.mp he
  exact hl (h.2.2 _ ((hu _ _).lt_of_ne hl₁.symm) ((hv _).lt_of_ne hl₂.symm))

theorem charge.next (h : charge U v e d) : ¬ charge U v (go e d) d := by
  rintro ⟨l,hl,hs,_⟩
  obtain ⟨k,_,ha,hb⟩ := h
  have he : k = l := hb.equal hs
  exact ha.1.ne (he.symm ▸ hl.1.symm)

theorem charge.across (h : charge U v e true) : ¬ charge U v (e+1+1) false := by
  rintro ⟨l,hl,hs,_⟩
  obtain ⟨k,_,ha,hb⟩ := h
  have ht : go (e+1+1) false = go e true := by simp [go]
  rw [ht] at hs
  have he : k = l := ha.equal hs
  exact hb.1.ne (he.symm ▸ hl.1.symm)

theorem charge.below (hu : ∀ i k, 0 ≤ U i k) (hv : ∀ k, 0 ≤ v k)
    (hp : Profile (reading U v)) (h : charge U v e d) :
    reading U v e < mass n ∧ mass n < reading U v e + reading U v (go e d) := by
  obtain ⟨k,⟨_,_,hl,hr⟩,ha,hb⟩ := h
  have he : reading U v e + reading U v (go (go e d) d) =
      mass n + radius n * reading U v (go e d) := by
    cases d
    · simpa only [go, Bool.false_eq_true,ite_false,sub_add_cancel,add_comm
        (reading U v (e-1-1))] using hp.trace (e-1)
    simpa [go] using hp.trace (e+1)
  rw [ha.read hu hv,hb.read hu hv] at he
  rw [ha.read hu hv]
  have hh := mul_lt_mul_of_pos_right hl ha.2.1
  have h' := mul_lt_mul_of_pos_right hr ha.2.1
  constructor <;> linarith only [he,hh,h']

theorem small_zero (hn : 3 ≤ n) (h : slack n a b < mass n) : slack n a b = 0 := by
  by_contra he
  have hp := minimum_slack hn (((upper n hn).nonneg a b).lt_of_ne (Ne.symm he))
  have he' : mass n = cos (theta n) - cos (3*theta n) := by
    change 2*cos (theta n)*(1-cos (2*theta n)) = _
    rw [← defect a,(step_slack a a).2.1,
      show ray a - (ray a + theta n) - 2*theta n = -(3*theta n) by ring,cos_neg]
  rw [he'] at h
  exact h.not_ge hp

theorem charge.hidden (hu : ∀ i k, 0 ≤ U i k) (hv : ∀ k, 0 ≤ v k)
    (hp : Profile (reading U v)) (h : charge U v e d) (j : Fin n) :
    reading U v ≠ fun i => slack n i j := by
  intro hj
  obtain ⟨hl,hr⟩ := h.below hu hv hp
  have he := hp.trace e
  rw [hj] at hl hr he
  have hz := small_zero (by have := hp.size;omega) hl
  have hn := hp.nonneg
  rw [hj] at hn
  simp only [hz,mul_zero,add_zero,zero_add] at he hr
  cases d
  · change mass n < slack n (e-1) j at hr
    linarith [hn (e+1)]
  change mass n < slack n (e+1) j at hr
  linarith [hn (e-1)]

def marks (U : Fin n → Fin r → ℝ) (v : Fin r → ℝ) : Finset (Fin n × Bool) :=
  univ.filter fun p => charge U v p.1 p.2

theorem charge_count (hu : ∀ i k, 0 ≤ U i k) (hv : ∀ k, 0 ≤ v k)
    (hp : Profile (reading U v)) : (marks U v).card ≤ 3 := by
  obtain ⟨p,hp'⟩ := hp.arc
  let A : Fin n × Bool := (p,true)
  let B : Fin n × Bool := (p+1,true)
  let C : Fin n × Bool := (p+1+1,true)
  let D : Fin n × Bool := (p,false)
  let E : Fin n × Bool := (p+1,false)
  let G : Fin n × Bool := (p+1+1,false)
  let pick (a b : Fin n × Bool) := if a ∈ marks U v then a else b
  have hits (a b z : Fin n × Bool) (hc : a ∈ marks U v → b ∉ marks U v)
      (hz : z ∈ marks U v) (ht : z = a ∨ z = b) : z = pick a b := by
    unfold pick
    split
    next h => exact ht.resolve_right (fun he => hc h (he ▸ hz))
    next h => exact ht.resolve_left (fun he => h (he ▸ hz))
  have h₁ : A ∈ marks U v → G ∉ marks U v := by
    intro ha hb
    exact charge.across (mem_filter.mp ha).2 (mem_filter.mp hb).2
  have h₂ : B ∈ marks U v → C ∉ marks U v := by
    intro ha hb
    exact charge.next (mem_filter.mp ha).2 (mem_filter.mp hb).2
  have h₃ : E ∈ marks U v → D ∉ marks U v := by
    intro ha hb
    have hh := charge.next (mem_filter.mp ha).2
    have he : go (p+1) false = p := by simp [go]
    change ¬ charge U v (go (p+1) false) false at hh
    rw [he] at hh
    exact hh (mem_filter.mp hb).2
  let S := ({pick A G,pick B C,pick E D} : Finset (Fin n × Bool))
  have hs : marks U v ⊆ S := by
    rintro ⟨x,d⟩ hx
    have he := hp' x ((mem_filter.mp hx).2.below hu hv hp).1
    have ht : ((x,d) = A ∨ (x,d) = G) ∨ ((x,d) = B ∨ (x,d) = C) ∨
        ((x,d) = E ∨ (x,d) = D) := by
      rcases he with rfl|rfl|rfl <;> cases d <;> simp [A,B,C,D,E,G]
    simp only [S,mem_insert,mem_singleton]
    exact ht.imp (hits _ _ _ h₁ hx) (Or.imp (hits _ _ _ h₂ hx) (hits _ _ _ h₃ hx))
  exact (card_le_card hs).trans ((card_insert_le ..).trans
    (Nat.succ_le_succ ((card_insert_le ..).trans (Nat.succ_le_succ (card_singleton _).le))))

theorem total_charges {B : Type*} {W : Finset B} {X : B → Fin r → ℝ}
    (hu : ∀ i k, 0 ≤ U i k) (hv : ∀ y ∈ W, ∀ k, 0 ≤ X y k)
    (hp : ∀ y ∈ W, Profile (reading U (X y))) {T : Finset (Fin n × Bool)}
    (h : ∀ p ∈ T, ∃ y ∈ W, charge U (X y) p.1 p.2) :
    T.card ≤ 3 * W.card := by
  have hs : T ⊆ W.biUnion (fun y => marks U (X y)) := by
    intro p ht
    obtain ⟨y,hy,he⟩ := h p ht
    exact mem_biUnion.mpr ⟨y,hy,mem_filter.mpr ⟨mem_univ _,he⟩⟩
  have hh := ((card_le_card hs).trans card_biUnion_le).trans
    (sum_le_sum (fun y hy => charge_count hu (hv y hy) (hp y hy)))
  simpa only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_comm] using hh

end RankCompetition.NR01.ContactTrace
