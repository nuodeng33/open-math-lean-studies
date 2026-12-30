import NormBlocks

namespace NormTensor

open Finset
noncomputable section

variable {k n : ℕ} {R : Type*} [CommRing R]

def Supported (w : Coeff k n R) : Prop := ∀ x, w x ≠ 0 → Tableau x

def synth (w : Coeff k n R) : Coeff k n R :=
  fun y => ∑ x, w x * block x y

theorem synth_killed {w : Coeff k n R} (h : Supported w) :
    KilledAll (synth w) := by
  intro i j ne y
  rw [move_eval]
  unfold synth
  rw [sum_comm]
  apply sum_eq_zero
  intro x _
  rw [←mul_sum]
  by_cases e : w x = 0
  · rw [e,zero_mul]
  · rw [←move_eval,block_killed (h x e).1 i j ne,mul_zero]

theorem synth_sub (a b : Coeff k n R) :
    synth (a - b) = synth a - synth b := by
  funext x
  simp [synth,sub_mul,sum_sub_distrib]

theorem support_sub {a b : Coeff k n R} (ha : Supported a) (hb : Supported b) :
    Supported (a - b) := by
  intro x h
  by_cases e : a x = 0
  · apply hb
    intro e'
    exact h (by simp [e,e'])
  · exact ha x e

theorem exists_lowest {c : Coeff k n R} (h : c ≠ 0) : ∃ x, Lowest c x := by
  classical
  let s := univ.filter fun x => c x ≠ 0
  have ne : s.Nonempty := by
    by_contra bad
    exact h (funext fun x => by
      change c x = 0
      by_contra hn
      exact bad ⟨x,mem_filter.mpr ⟨mem_univ _,hn⟩⟩)
  obtain ⟨x,hx,le⟩ := exists_min_image s toLex ne
  refine ⟨x,(mem_filter.mp hx).2,?_⟩
  intro y lt
  by_contra hn
  exact (not_le.mpr lt) (le y (mem_filter.mpr ⟨mem_univ _,hn⟩))

theorem leading_value {w : Coeff k n R} (h : Supported w)
    {x : Word k n} (lo : Lowest w x) : synth w x = w x := by
  unfold synth
  rw [sum_eq_single x]
  · rw [block_diag,mul_one]
  · intro y _ ne
    by_cases eq : w y = 0
    · rw [eq,zero_mul]
    have yx : toLex y ≠ toLex x := fun e => ne (congrArg ofLex e)
    have lt : toLex x < toLex y := (lt_or_gt_of_ne yx).resolve_left
      (fun e => eq (lo.2 y e))
    rw [block_before (h y eq).2 lt,mul_zero]
  · simp

theorem synth_injective {a b : Coeff k n R} (ha : Supported a) (hb : Supported b)
    (eq : synth a = synth b) : a = b := by
  by_contra ne
  obtain ⟨x,lo⟩ := exists_lowest (sub_ne_zero.mpr ne)
  have h := leading_value (support_sub ha hb) lo
  rw [synth_sub,eq,sub_self] at h
  exact lo.1 h.symm

def upper (c : Coeff k n R) : Finset (Word k n) := by
  classical
  exact univ.filter fun y => ∃ z, c z ≠ 0 ∧ toLex z ≤ toLex y

@[simp] theorem mem_upper {c : Coeff k n R} {y : Word k n} :
    y ∈ upper c ↔ ∃ z, c z ≠ 0 ∧ toLex z ≤ toLex y := by
  classical
  simp [upper]

def reduce (c : Coeff k n R) (x : Word k n) : Coeff k n R :=
  fun y => c y - c x * block x y

theorem reduces {c : Coeff k n R} {x : Word k n} (lo : Lowest c x) (hx : Lattice x) :
    (upper (reduce c x)).card < (upper c).card := by
  have gt {z} (h : reduce c x z ≠ 0) : toLex x < toLex z := by
    rcases lt_trichotomy (toLex z) (toLex x) with e|e|e
    · exact (h (by simp [reduce,lo.2 z e,block_before hx e])).elim
    · have eq : z = x := congrArg ofLex e
      exact (h (by simp [reduce,eq,block_diag])).elim
    · exact e
  have sub : upper (reduce c x) ⊆ upper c := by
    intro y hy
    obtain ⟨z,hz,le⟩ := mem_upper.mp hy
    exact mem_upper.mpr ⟨x,lo.1,(gt hz).le.trans le⟩
  apply card_lt_card
  apply (ssubset_iff_of_subset sub).mpr
  refine ⟨x,mem_upper.mpr ⟨x,lo.1,le_rfl⟩,?_⟩
  intro hx'
  obtain ⟨z,hz,le⟩ := mem_upper.mp hx'
  exact (gt hz).not_ge le

theorem reduce_killed {c : Coeff k n R} (e : KilledAll c)
    {x : Word k n} (hb : Balanced x) : KilledAll (reduce c x) := by
  intro i j ne y
  rw [move_eval]
  unfold reduce
  rw [sum_sub_distrib,←mul_sum,←move_eval,←move_eval,
      e i j ne, block_killed hb i j ne,mul_zero,sub_zero]

def bump (w : Coeff k n R) (x : Word k n) (a : R) : Coeff k n R :=
  fun y => w y + if x = y then a else 0

theorem bump_support {w : Coeff k n R} (hw : Supported w)
    {x : Word k n} (ht : Tableau x) (a : R) : Supported (bump w x a) := by
  intro y hy
  by_cases eq : x = y
  · exact eq ▸ ht
  · apply hw
    simpa [bump,eq] using hy

theorem synth_bump (w : Coeff k n R) (x : Word k n) (a : R) (y : Word k n) :
    synth (bump w x a) y = synth w y + a * block x y := by
  simp [synth,bump,add_mul,ite_mul,sum_add_distrib]

variable [IsDomain R] [CharZero R]

theorem produce {c : Coeff k n R} (e : KilledAll c) :
    ∃ w, Supported w ∧ synth w = c := by
  generalize hm : (upper c).card = m
  induction m using Nat.strong_induction_on generalizing c with
  | ind m ih =>
      by_cases hz : c = 0
      · refine ⟨0,fun x hx => (hx rfl).elim,?_⟩
        rw [hz]
        funext y
        simp [synth]
      obtain ⟨x,lo⟩ := exists_lowest hz
      have hb := balanced e lo.1
      have hl := lattice_lead e lo
      obtain ⟨w,hw,he⟩ := ih _ ((reduces lo hl).trans_eq hm) (reduce_killed e hb) rfl
      refine ⟨bump w x (c x),bump_support hw ⟨hb,hl⟩ _,?_⟩
      funext y
      rw [synth_bump,he,reduce,sub_add_cancel]

theorem edge_exact {G : Fin n → Fin n → Prop} (hc : ∀ i j, Chain G i j)
    (noLoop : ∀ i, ¬G i i) (c : Coeff k n R) :
    (∀ i j, G i j → Killed c i j) ↔ ∃! w, Supported w ∧ synth w = c := by
  constructor
  · intro he
    obtain ⟨w,hw,eq⟩ := produce (spread hc he)
    exact ⟨w,⟨hw,eq⟩, fun y hy => synth_injective hy.1 hw (hy.2.trans eq.symm)⟩
  · rintro ⟨w,⟨hw,rfl⟩,_⟩ i j h
    exact synth_killed hw i j (fun eq => noLoop i (eq.symm ▸ h))

theorem multiple {G : Fin n → Fin n → Prop} (hc : ∀ i j, Chain G i j)
    {c : Coeff k n R} (he : ∀ i j, G i j → Killed c i j)
    {x : Word k n} (hx : c x ≠ 0) (i : Fin n) : k = n * (occ x i).card :=
  rect_size (balanced (spread hc he) hx) i

end
end NormTensor
