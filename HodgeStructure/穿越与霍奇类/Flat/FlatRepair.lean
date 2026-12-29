import FlatOrder

open PowerSeries Finset
open scoped Classical PowerSeries.WithPiTopology
noncomputable section

namespace FlatMotion

variable {M N e u : ℕ} {p : Germ}

theorem elevated (h : Starts p e) (hu : 0 < u) (J : Finset (Fin M)) :
    (↑(J.card * e + u) : ℕ∞) ≤ ∑ j ∈ J, order (eqn p (slope j)) ↔
     ∃ j ∈ J, ∀ m < e+u, coeff m (eqn p (slope j)) = 0 := by
  by_cases hd : ∃ j ∈ J, coeff e (eqn p (slope j)) = 0
  · obtain ⟨j,hj,h0⟩ := hd
    have hn : ∀ i ∈ J.erase j, coeff e (eqn p (slope i)) ≠ 0 := by
      intro i hi ht
      exact (mem_erase.mp hi).1 (tangent_unique h ht h0)
    have hcount : J.card * e + u = (J.erase j).card * e + (e+u) := by
      conv => lhs; rw [← card_erase_add_one hj, add_mul, one_mul, add_assoc]
    rw [← sum_erase_add _ _ hj, ordinary h _ hn, hcount, Nat.cast_add,
        ENat.add_le_add_iff_left (ENat.natCast_ne_top _), nat_le_order_iff]
    refine ⟨fun h' => ⟨j,hj,h'⟩, ?_⟩
    rintro ⟨i,_,hi⟩
    exact (tangent_unique h (hi e (by omega)) h0) ▸ hi
  · push Not at hd
    rw [ordinary h J hd, ENat.natCast_le_natCast]
    constructor
    · omega
    · rintro ⟨i,hi,h'⟩
      exact (hd i hi (h' e (by omega))).elim

def agrees (p q : Germ) (n : ℕ) : Prop :=
  ∀ i < n, coeff i p.val.1 = coeff i q.val.1 ∧ coeff i p.val.2 = coeff i q.val.2

variable (F : Fin M → Finset (Fin N)) (b : ℕ)

def deeper (p : Germ) (e u : ℕ) (i : Fin N) : Prop :=
  ↑((b+1) * ((muls F i).card * e + u)) ≤ order (test F b p i)

theorem deeper_iff (h : Starts p e) (hu : 0 < u) (i : Fin N) :
    deeper F b p e u i ↔
      ∃ j, i ∈ F j ∧ ∀ m < e+u, coeff m (eqn p (slope j)) = 0 := by
  rw [deeper,price,elevated h hu]
  simp [muls]

/-- Repair all requested equations at once, retaining the specified prefix. -/
theorem repair (h : Starts p e) (hu : 0 < u) (A : Finset (Fin N)) :
    (∀ i ∈ A, deeper F b p e u i) ↔
    ∃ q : Germ, agrees p q (e+u) ∧ ∀ i ∈ A, test F b q i = 0 := by
  constructor
  · intro ha
    by_cases hA : A.Nonempty
    · obtain ⟨i,hi⟩ := hA
      obtain ⟨j,_,hj⟩ := (deeper_iff F b h hu i).mp (ha i hi)
      have hj' := hj e (by omega)
      have hx : p.val.1 ≠ 0 := by
        intro hx
        exact nonvertical h _ hj' (by rw [hx, map_zero])
      let q : Germ := ⟨(p.val.1, C (slope j) * p.val.1),
        p.property.1, by simp [p.property.1], Or.inl hx⟩
      refine ⟨q,?_,?_⟩
      · intro m hm
        refine ⟨rfl,?_⟩
        change coeff m _ = coeff m (C (slope j) * p.val.1)
        rw [coeff_C_mul]
        exact sub_eq_zero.mp ((coeff_eqn _ _ _).symm.trans (hj m hm))
      · intro d hd
        obtain ⟨l,hl,he⟩ := (deeper_iff F b h hu d).mp (ha d hd)
        have heq := tangent_unique h (he e (by omega)) hj'
        exact (fixed_iff F b q d).mpr ⟨j,heq ▸ hl,sub_self _⟩
    · refine ⟨p,fun _ _ => ⟨rfl,rfl⟩,fun i hi => ?_⟩
      exact (hA ⟨i,hi⟩).elim
  · rintro ⟨q,hq,ha⟩ i hi
    obtain ⟨j,hj,he⟩ := (fixed_iff F b q i).mp (ha i hi)
    refine (deeper_iff F b h hu i).mpr ⟨j,hj,?_⟩
    intro m hm
    rw [coeff_eqn,(hq m hm).1,(hq m hm).2,← coeff_eqn,he,map_zero]

end FlatMotion
end