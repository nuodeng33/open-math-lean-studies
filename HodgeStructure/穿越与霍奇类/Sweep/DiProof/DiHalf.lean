import DiFlow

/-! The unique nonzero point killed by two, and one-point sumset growth. -/
namespace DiHalf
open Finset DiFlow

variable {d : ℕ} [NeZero (2*d)]

theorem halfPos : 0 < d := by
  have := NeZero.ne (2*d)
  omega

theorem halfNe : (d : (ZMod (2*d))) ≠ 0 := by
  have := halfPos (d:=d)
  intro e
  exact (Nat.ne_of_gt this)
    (Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ _).mp e) (by omega))

omit [NeZero (2*d)] in
theorem halfTwice : (d : (ZMod (2*d))) + d = 0 := by
  rw [← Nat.cast_add, ← two_mul, ZMod.natCast_self]

theorem dichotomy (x : (ZMod (2*d))) (h : x+x=0) : x = 0 ∨ x = d := by
  have hz : ((2*x.val:ℕ) : (ZMod (2*d))) = 0 := by
    rw [two_mul x.val,Nat.cast_add,ZMod.natCast_zmod_val,h]
  have hd := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)
    ((ZMod.natCast_eq_zero_iff _ _).mp hz)
  by_cases hv : x.val = 0
  · left
    simpa [hv] using (ZMod.natCast_zmod_val x).symm
  · right
    exact (ZMod.natCast_zmod_val x).symm.trans <|
      congrArg (fun z : ℕ => (z : (ZMod (2*d)))) (Nat.eq_of_dvd_of_lt_two_mul hv hd x.val_lt)

theorem halfMul {u : (ZMod (2*d))} (hu : IsUnit u) : (d : (ZMod (2*d))) * u = d := by
  apply (dichotomy _ (by rw [← add_mul,halfTwice,zero_mul])).resolve_left
  intro e
  exact halfNe (d:=d) (hu.mul_right_cancel (e.trans (zero_mul u).symm))

variable {S T : Finset (ZMod (2*d))} {u : (ZMod (2*d))}

omit [NeZero (2*d)] in
theorem predecessor (sub : S ⊆ T) (hz : 0 ∈ S)
    (ht : ∀ x ∈ S, x + u ∈ T) (hn : -u ∉ S) (hc : T.card ≤ S.card+1) :
    ∀ x ∈ S, x ≠ 0 → x - u ∈ S := by
  let f : (ZMod (2*d)) → (ZMod (2*d)) := (· + u)
  have hf : Function.Injective f := fun _ _ h => add_right_cancel h
  have hi : S.image f ⊆ T.erase 0 := by
    intro z h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    apply mem_erase.mpr
    refine ⟨?_,ht _ hx⟩
    intro h0
    have hx' : x = -u := eq_neg_of_add_eq_zero_left h0
    exact hn (hx' ▸ hx)
  have hi' : S.image f = T.erase 0 := by
    apply eq_of_subset_of_card_le hi
    rw [card_image_of_injective _ hf]
    have := card_erase_add_one (sub hz)
    omega
  intro x hx hne
  have hh : x ∈ T.erase 0 := mem_erase.mpr ⟨hne,sub hx⟩
  rw [← hi'] at hh
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hh
  simpa [f] using hy

omit [NeZero (2*d)] in
theorem down (hu : IsUnit u) (hp : ∀ x ∈ S, x ≠ 0 → x-u ∈ S)
    (j : ℕ) (hj : j < 2*d) (hm : (j : (ZMod (2*d)))*u ∈ S) :
    ∀ k ≤ j, (k : (ZMod (2*d)))*u ∈ S := by
  induction j with
  | zero =>
    intro k hk
    simpa [Nat.eq_zero_of_le_zero hk] using hm
  | succ j ih =>
    intro k hk
    by_cases h : k = j+1
    · simpa [h] using hm
    have hne : ((↑(j+1 : ℕ) : (ZMod (2*d))) * u) ≠ 0 := by
      intro e
      have h0 := eqCoord (i:=j+1) (j:=0) hu hj (by omega) (by simpa using e)
      omega
    have hm' := hp _ hm hne
    rw [Nat.cast_succ,add_mul,one_mul,add_sub_cancel_right] at hm'
    exact ih (by omega) hm' _ (by omega)

theorem low (hu : IsUnit u) (hp : ∀ x ∈ S, x ≠ 0 → x-u ∈ S)
    (hd : (d : (ZMod (2*d))) ∉ S) {x : (ZMod (2*d))} (hx : x ∈ S) :
    ∃ k : ℕ, k < d ∧ x = k * u := by
  obtain ⟨k,hk,rfl⟩ := coordinate hu x
  refine ⟨k,?_,rfl⟩
  by_contra! h
  exact hd (by simpa [halfMul hu] using down hu hp _ hk hx _ h)

theorem stepMem (hu : IsUnit u) (hp : ∀ x ∈ S, x ≠ 0 → x-u ∈ S)
    (hc : 2 ≤ S.card) : u ∈ S := by
  obtain ⟨x,hx,hx'⟩ := exists_mem_notMem_of_card_lt_card
    (s:={0}) (t:=S) (by simp;omega)
  obtain ⟨k,hk,rfl⟩ := coordinate hu x
  have h0 : k ≠ 0 := by intro e; apply hx'; simp [e]
  simpa using down hu hp _ hk hx 1 (by omega)

theorem uniqueStep (hu : IsUnit u) {v : (ZMod (2*d))} (hv : IsUnit v)
    (hp : ∀ x ∈ S, x ≠ 0 → x-u ∈ S)
    (hq : ∀ x ∈ S, x ≠ 0 → x-v ∈ S)
    (hc : 2 ≤ S.card) (hd : (d : (ZMod (2*d))) ∉ S) : v = u := by
  have hd0 := halfPos (d:=d)
  have hne : u ≠ 0 := by
    intro h
    have hh := halfMul hu
    rw [h,mul_zero] at hh
    exact halfNe hh.symm
  obtain ⟨k,hk,hv'⟩ := low hu hp hd (stepMem hv hq hc)
  obtain ⟨l,hl,hl'⟩ := low hu hp hd (hq u (stepMem hu hp hc) hne)
  have e : ((↑(k+l:ℕ) : (ZMod (2*d)))*u) = (↑(1:ℕ) : (ZMod (2*d)))*u := by
    rw [Nat.cast_add,add_mul,← hv',← hl',Nat.cast_one,one_mul]
    abel
  have eq := eqCoord hu (i:=k+l) (j:=1) (by omega) (by omega) e
  have hn : k ≠ 0 := by
    intro h
    rw [h,Nat.cast_zero,zero_mul] at hv'
    have hh := halfMul hv
    rw [hv',mul_zero] at hh
    exact halfNe hh.symm
  simpa [show k = 1 by omega] using hv'

end DiHalf
