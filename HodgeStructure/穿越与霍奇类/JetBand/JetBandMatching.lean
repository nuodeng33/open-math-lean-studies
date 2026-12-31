import JetBandRows

namespace JetBand

variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    {F : Layers A} {G : Layers B} {H : Layers C}
variable {D : Step F G} {E : Step G H} {m p : ℕ}

theorem one_le_line (hm : 2 ≤ m) (hp : 2 ≤ p) (i : ℕ) :
    order 1 p i ≤ line m p i := by
  have h := cut_large hm hp
  unfold order line
  rw [one_mul]
  omega

theorem one_le_low (hm : 2 ≤ m) (hp : 2 ≤ p) (i : ℕ) :
    order 1 p i ≤ low m p i :=
  le_min (Nat.mul_le_mul_right _ (by omega)) (one_le_line hm hp i)

theorem split_tail {z : ℕ → B} (hz : z ∈ band G (tail m p)) :
    ∃ w ∈ band G (order m p), z - w ∈ band G (line m p) := by
  refine ⟨fun i => if i < p then 0 else z i,?_,?_⟩
  · intro i
    change (if i < p then 0 else z i) ∈ G.val i (order m p i)
    by_cases h : i < p
    · rw [ite_eq_left h]
      exact (G.val i _).zero_mem
    · rw [ite_eq_right h]
      have hi := hz i
      simpa only [tail,ite_eq_right h,order,Nat.sub_eq_zero_of_le (Nat.le_of_not_lt h),
        Nat.mul_zero] using hi
  · intro i
    rw [Pi.sub_apply]
    by_cases h : i < p
    · rw [ite_eq_left h,sub_zero]
      simpa only [tail,ite_eq_left h] using hz i
    · rw [ite_eq_right h,sub_self]
      exact (G.val i _).zero_mem

/-- z represents the full filtered class. t is a chosen truncated class
before taking its ordinary first component. -/
def Match (D : Step F G) (m p : ℕ) (z t : ℕ → B) : Prop :=
  ∃ u ∈ band F (order 1 p), z - diff D u - t ∈ band G (line m p)

/-- Adjusting moves by a boundary in the smaller of the two filtrations
only in columns where its order is high enough. -/
def Pair (D : Step F G) (E : Step G H) (m p : ℕ) (z t : ℕ → B) : Prop :=
  ∃ x ∈ band G (order m p), diff E x = 0 ∧
     (∃ u ∈ band F (order 1 p), z - diff D u = x) ∧
     (∃ v ∈ band F (low m p), x - diff D v - t ∈ band G (line m p))

theorem direct_match (hm : 2 ≤ m) (hp : 2 ≤ p)
    {z t : ℕ → B} (P : Pair D E m p z t) : Match D m p z t := by
  obtain ⟨x,_,_,⟨u,hu,h⟩,v,hv,h'⟩ := P
  refine ⟨u+v,(band F _).add_mem hu (band_le F (one_le_low hm hp) hv),?_⟩
  rw [map_add,← sub_sub,h]
  exact h'

theorem solve_diff (R : Rows D E) (hm : 2 ≤ m) (hp : 2 ≤ p)
    {x w : ℕ → B} (h : diff E x = 0) (hw : w ∈ band G (order m p))
    (hg : x - w ∈ band G (line m p)) :
    ∃ v ∈ band F (line m p), x - diff D v ∈ band G (order m p) := by
  have he : diff E (x-w) ∈ band H (high m p) := by
    apply (band_inter H (a := order m p) (b := line m p) _).mpr
    refine ⟨?_,diff_mem E (line_descends _ _) hg⟩
    rw [map_sub,h,zero_sub]
    exact (band H _).neg_mem (diff_mem E (order_descends hm p) hw)
  obtain ⟨v,hv,hx⟩ := row_exact R (line_descends _ _) (high_descends hm _)
    (line_to_high hm hp) hg he
  have h' := ((band_inter G (a := order m p) (b := line m p) _).mp hx).1
  rw [sub_right_comm] at h'
  exact ⟨v,hv,by simpa only [sub_add_cancel] using (band G _).add_mem h' hw⟩

theorem simultaneous (R : Rows D E) (hm : 2 ≤ m) (hp : 2 ≤ p)
    (z t : ℕ → B) (hz : diff E z = 0) (ht : t ∈ band G (tail m p)) :
    Pair D E m p z t ↔ Match D m p z t := by
  refine ⟨direct_match hm hp, ?_⟩
  rintro ⟨u,hu,hm'⟩
  obtain ⟨w,hw,hg⟩ := split_tail ht
  have hx : diff E (z - diff D u) = 0 := by rw [map_sub,hz,R.sq,sub_zero]
  have hh : z - diff D u - w ∈ band G (line m p) := by
    simpa only [sub_add_sub_cancel] using (band G _).add_mem hm' hg
  obtain ⟨v,hv,h'⟩ := solve_diff R hm hp hx hw hh
  refine ⟨_,h',?_,⟨u+v,(band F _).add_mem hu (band_le F (one_le_line hm hp) hv),?_⟩,
    0,(band F _).zero_mem,?_⟩
  · rw [map_sub,hx,R.sq,sub_zero]
  · rw [map_add,sub_sub]
  · rw [map_zero,sub_zero,sub_right_comm]
    exact (band G _).sub_mem hm' (diff_mem D (line_descends _ _) hv)

end JetBand
