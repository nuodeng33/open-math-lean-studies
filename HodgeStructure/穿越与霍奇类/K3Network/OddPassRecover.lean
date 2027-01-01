import OddPassChange

namespace KSOdd

variable {R ι : Type*} [CommRing R] [Fintype ι]

def Solve (I : Ideal R) (x y : ι → R) (u : R) : Prop :=
   ∃ p q : ι → R, (∀ i, One I (p i) ∧ One I (q i)) ∧
     (∑ i, (p i*x i+q i*y i)) = 0 ∧ ∃ s : R, u * (∏ i, p i * q i) = s^2

def Test (x y : ι → R) (u : R) : Prop :=
  ∃ (H : ι → ι → R) (s : R), Skew H ∧
    s^2 - u * (∏ i, Adjust x H i) ∈ cut x y (Adjust x H)

theorem normalize {I : Ideal R} (hi : I ≤ Ring.jacobson R)
    {x y : ι → R} {u : R} (sol : Solve I x y u) :
    ∃ (l q : ι → R) (s : R), (∀ i, One I (l i) ∧ One I (q i)) ∧
      (∑ i, q i * (l i*x i+y i)) = 0 ∧ s^2 = u * ∏ i, l i := by
  obtain ⟨p,q,hpq,hz,s,hs⟩ := sol
  choose v hv using fun i => isUnit_iff_exists_inv.mp (scale hi (hpq i).2)
  refine ⟨fun i => p i*v i, q, s * ∏ i, v i, ?_, ?_, ?_⟩
  · exact fun i => ⟨merge (hpq i).1 (invert (hpq i).2 (hv i)), (hpq i).2⟩
  · refine Eq.trans (Finset.sum_congr rfl ?_) hz
    intro i _
    rw [mul_add,← mul_assoc,show q i*(p i*v i)=p i by
      rw [mul_left_comm,hv,mul_one]]
  rw [mul_pow, ← hs, mul_assoc, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl ?_
  intro i _
  rw [pow_two, ← mul_assoc, mul_assoc (p i), hv, mul_one]

theorem residue {J : Ideal R} {a b : ι → R}
    (hs : ∀ i, a i - b i ∈ J) :
    (∏ i,a i) - (∏ i,b i) ∈ J := by
  suffices ∀ s : Finset ι, (∏ i ∈ s,a i) - (∏ i ∈ s,b i) ∈ J by
    exact this Finset.univ
  classical
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      show ∀ z w : R, a i*z-b i*w=(a i-b i)*z + b i*(z-w) from
        fun _ _ => by ring]
    exact J.add_mem (J.mul_mem_right _ (hs i)) (J.mul_mem_left _ ih)

def RegularCuts (I : Ideal R) (x y : ι → R) : Prop :=
  ∀ (l q : ι → R), (∀ i, One I (l i) ∧ One I (q i)) →
    (∑ i, q i * (l i*x i+y i)) = 0 → RegularModulo x (cut x y l)

theorem necessary {I : Ideal R} (hi : I ≤ Ring.jacobson R)
    {x y : ι → R} (hx : ∀ i, x i ∈ I) (hz : (∑ i, (x i+y i)) = 0)
    (reg : RegularCuts I x y) {u : R} (sol : Solve I x y u) :
    Test x y u := by
  obtain ⟨l,q,s,hs,ht,hu⟩ := normalize hi sol
  obtain ⟨H,hH,hb⟩ := prepare hz (reg l q hs ht)
  refine ⟨H,s,hH,?_⟩
  rw [hu, ← mul_sub]
  exact shrink hi hx y _ _ hb ((cut x y l).mul_mem_left _ (residue hb))

end KSOdd
