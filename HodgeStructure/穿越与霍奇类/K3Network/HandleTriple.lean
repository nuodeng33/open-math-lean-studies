import HandleEntry

namespace Handle

variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V]

namespace Entry

def pivot (P : Entry K V) : V := (1/2:K) • P.center

variable [NeZero (2:K)]

theorem center_twice (P : Entry K V) : P.pivot + P.pivot = P.center := by
  unfold pivot
  rw [← two_smul K, smul_smul, one_div, mul_inv_cancel₀ (NeZero.ne _), one_smul]

theorem gen (P : Entry K V) (i : Bool) :
    P.t i = P.pivot - P.entry i P.pivot := (P.realized i).symm

def triple (L M R : Entry K V) (i j : Bool) : V :=
  L.t i + L.entry i M.center - L.entry i (R.t j)

theorem triple_eq (L M R : Entry K V) (i j : Bool) :
    L.triple M R i j =
      M.pivot + L.entry i (R.entry j M.pivot) +
      ((L.pivot - M.pivot) - L.entry i (L.pivot - M.pivot)) -
      L.entry i ((R.pivot - M.pivot) - R.entry j (R.pivot - M.pivot)) := by
  rw [triple, L.gen i, R.gen j, ← M.center_twice]
  simp only [map_add, map_sub]
  abel

def tripleTest (L M R : Entry K V) : Prop :=
  ∀ i j, ∃ w : V, L.triple M R i j = w + L.entry i (R.entry j w)

theorem project {A B : V →ₗ[K] V} (ha : ∀ x, A (A x) = x) (hb : ∀ x, B (B x) = x)
    (hc : ∀ x, A (B x) = B (A x)) {x y z : V}
    (he : (x - A x) - A (y - B y) = z + A (B z)) :
    (x - A x) + B (x - A x) = 0 ∧ (y - B y) + A (y - B y) = 0 := by
  have hh : A ((x - A x) - A (y - B y)) = B ((x - A x) - A (y - B y)) := by
    rw [he, map_add, ha, map_add, hc z, hb, add_comm]
  have hk : (x - A x) + B (x - A x) = -((y - B y) + A (y - B y)) := by
    rw [eq_neg_iff_add_eq_zero]
    calc
      _ = B ((x - A x) - A (y - B y)) - A ((x - A x) - A (y - B y)) := by
        simp only [map_sub, ha, hb, ← hc]
        abel
      _ = 0 := sub_eq_zero.mpr hh.symm
  have hn : A ((x - A x) + B (x - A x)) = -((x - A x) + B (x - A x)) := by
    rw [map_add,hc (x - A x),map_sub,ha]
    simp only [map_sub]
    abel
  have hp : A ((x - A x) + B (x - A x)) = (x - A x) + B (x - A x) := by
    rw [hk, map_neg, map_add, ha, add_comm (A (y - B y))]
  have hx := Pair.two (K := K) _ (hp.symm.trans hn)
  rw [hx, eq_comm, neg_eq_zero] at hk
  exact ⟨hx,hk⟩

theorem matching {L M R : Entry K V} (hc : ∀ i j x,
    L.entry i (R.entry j x) = R.entry j (L.entry i x))
    (ht : L.tripleTest M R) :
    L.pivot = M.pivot ∧ R.pivot = M.pivot := by
  let x := L.pivot - M.pivot
  let y := R.pivot - M.pivot
  have hv (i j : Bool) :
      (x - L.entry i x) + R.entry j (x - L.entry i x) = 0 ∧
      (y - R.entry j y) + L.entry i (y - R.entry j y) = 0 := by
    obtain ⟨z,hz⟩ := ht i j
    rw [triple_eq] at hz
    apply project (L.inv i) (R.inv j) (hc i j) (z := z - M.pivot)
    calc
      _ = L.triple M R i j - (M.pivot + L.entry i (R.entry j M.pivot)) := by
        rw [triple_eq]
        unfold x y
        abel
      _ = _ := by rw [triple_eq, hz]; simp only [map_sub]; abel
  constructor
  · apply sub_eq_zero.mp
    apply L.no_pos
    intro i
    suffices x - L.entry i x = 0 from (sub_eq_zero.mp this).symm
    apply R.no_neg
    intro j
    exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans (hv i j).1)
  · apply sub_eq_zero.mp
    apply R.no_pos
    intro j
    suffices y - R.entry j y = 0 from (sub_eq_zero.mp this).symm
    apply L.no_neg
    intro i
    exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans (hv i j).2)

end Entry

end Handle
