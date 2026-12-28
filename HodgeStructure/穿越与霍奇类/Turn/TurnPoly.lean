import TurnBasic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Order.Interval.Finset.Nat

open Finset Polynomial
open scoped Classical
noncomputable section
namespace SpectralMenu

private theorem two_pow_injective : Function.Injective (fun n : ℕ => (2 : ℂ)^n) := by
  intro i j h
  apply Nat.pow_right_injective (a := 2) (le_refl 2)
  change (2 : ℕ)^i = (2 : ℕ)^j
  change (2 : ℂ)^i = (2 : ℂ)^j at h
  exact_mod_cast h

/-- The signal is the evaluation of this polynomial at the distinct points 2^n. -/
def weightPolynomial {r : ℕ} (x : Profile r) : ℂ[X] :=
  ∑ i : Fin r, C (x.val i) * X ^ i.val

theorem weightPolynomial_eval {r : ℕ} (x : Profile r) (n : ℕ) :
    eval ((2 : ℂ)^n) (weightPolynomial x) = signal x n := by
  unfold weightPolynomial signal
  rw [eval_finsetSum]
  apply sum_congr rfl
  intro i _
  rw [eval_mul, eval_C, eval_pow, eval_X, ← pow_mul, Nat.mul_comm, pow_mul]
  rfl

theorem weightPolynomial_const {r : ℕ} (hr : 0 < r) (x : Profile r) :
    (weightPolynomial x).coeff 0 = 1 := by
  let i : Fin r := ⟨0, hr⟩
  rw [coeff_zero_eq_eval_zero, weightPolynomial, eval_finsetSum,
    sum_eq_single_of_mem i (mem_univ i)]
  · simp only [eval_mul, eval_C, eval_one, x.property i rfl,
      show i.val = 0 from rfl, pow_zero, one_mul]
  · intro j _ hji
    have hj : j.val ≠ 0 := fun h => hji (Fin.ext h)
    simp only [eval_mul, eval_C, eval_pow, eval_X, zero_pow hj, mul_zero]

theorem weightPolynomial_degree {r : ℕ} (x : Profile r) :
    (weightPolynomial x).natDegree ≤ r - 1 := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)

/-- All natural-number locations where a profile vanishes. -/
def profileZeros {r : ℕ} (x : Profile r) : Finset ℕ :=
  (weightPolynomial x).roots.toFinset.preimage (fun i : ℕ => (2 : ℂ)^i)
    two_pow_injective.injOn

theorem mem_profileZeros {r : ℕ} (hr : 0 < r) (x : Profile r) (n : ℕ) :
    n ∈ profileZeros x ↔ signal x n = 0 := by
  have hp : weightPolynomial x ≠ 0 := by
    intro h
    have hc := weightPolynomial_const hr x
    rw [h, coeff_zero] at hc
    exact zero_ne_one hc
  rw [profileZeros, mem_preimage, Multiset.mem_toFinset, mem_roots hp,
    Polynomial.IsRoot, weightPolynomial_eval]

theorem card_profileZeros {r : ℕ} (x : Profile r) :
    (profileZeros x).card ≤ r-1 := by
  have hc : (profileZeros x).card ≤ (weightPolynomial x).roots.toFinset.card := by
    apply card_le_card_of_injOn (fun i : ℕ => (2 : ℂ)^i) _ two_pow_injective.injOn
    intro i hi
    exact mem_preimage.mp hi
  exact hc.trans ((Multiset.toFinset_card_le _).trans
    ((card_roots' _).trans (weightPolynomial_degree x)))

/-- Every set of fewer than r locations occurs as a zero set.
The factor with prescribed root a is normalized to 1 - X/a. -/
theorem fit_zeros {r : ℕ} (S : Finset ℕ) (hS : S.card < r) :
    ∃ x : Profile r, ∀ n : ℕ, signal x n = 0 ↔ n ∈ S := by
  let f : ℕ → ℂ[X] := fun i => 1 - C (((2 : ℂ)^i)⁻¹) * X
  let p : ℂ[X] := ∏ i ∈ S, f i
  have hp : p.natDegree < r := by
    have hf : ∀ i ∈ S, (f i).natDegree ≤ 1 := by
      intro i _
      apply (natDegree_sub_le _ _).trans
      apply max_le
      · simp
      · exact (natDegree_C_mul_le _ _).trans (le_of_eq natDegree_X)
    have ht := (natDegree_prod_le S f).trans (sum_le_sum hf)
    exact lt_of_le_of_lt (by simpa [p] using ht) hS
  have hc : p.coeff 0 = 1 := by
    rw [coeff_zero_eq_eval_zero]
    simp [p, f, eval_prod]
  let x : Profile r := ⟨fun i => p.coeff i.val, by
    intro i hi
    change p.coeff i.val = 1
    rw [hi]
    exact hc⟩
  have hpx : weightPolynomial x = p := by
    change (∑ i : Fin r, C (p.coeff i.val) * X ^ i.val) = p
    rw [Fin.sum_univ_eq_sum_range (fun i => C (p.coeff i) * X ^ i) r]
    exact (p.as_sum_range_C_mul_X_pow' hp).symm
  refine ⟨x, ?_⟩
  intro n
  rw [← weightPolynomial_eval, hpx, show p = ∏ i ∈ S, f i from rfl,
    eval_prod, Finset.prod_eq_zero_iff]
  have he (i : ℕ) : eval ((2 : ℂ)^n) (f i) = 0 ↔ n = i := by
    have h0 : (2 : ℂ)^i ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [show f i = 1 - C (((2 : ℂ)^i)⁻¹) * X from rfl,
      eval_sub, eval_one, eval_mul, eval_C, eval_X, sub_eq_zero, eq_comm,
      inv_mul_eq_one₀ h0, two_pow_injective.eq_iff, eq_comm]
  simp only [he]
  exact ⟨fun ⟨i, hi, hi'⟩ => hi'.symm ▸ hi, fun hn => ⟨n, hn, rfl⟩⟩

/-- The earliest successful endpoint uses g-1 more roots to its left. -/
theorem good_card_le {r g b N : ℕ} (hg : 0 < g) (hr : g < r) (hb : r ≤ b+1)
    (x : Profile r) :
    (univ.filter (good g b N x)).card ≤ r-g := by
  let S := univ.filter (good g b N x)
  change S.card ≤ r-g
  by_cases hs : S.Nonempty
  · let m := S.min' hs
    let e : Fin N → ℕ := fun i => b + i.val
    let A := Ico (e m + 1 - g) (e m)
    have hA : A.card = g-1 := by
      dsimp [A, e]
      rw [Nat.card_Ico]
      omega
    have hm : m ∈ S := S.min'_mem hs
    have he : Function.Injective e := by
      intro i j hij
      exact Fin.ext (Nat.add_left_cancel hij)
    have hdis : Disjoint A (S.image e) := by
      rw [Finset.disjoint_left]
      intro n hn hn'
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hn'
      have hi' : m.val ≤ i.val := S.min'_le i hi
      have hm' : e i < e m := (mem_Ico.mp hn).2
      unfold e at hm'
      omega
    have hsub : A ∪ S.image e ⊆ profileZeros x := by
      intro n hn
      rw [mem_profileZeros (by omega) x]
      rcases mem_union.mp hn with h | h
      · obtain ⟨h1,h2⟩ := mem_Ico.mp h
        have hm' : good g b N x m := (mem_filter.mp hm).2
        unfold e at h1 h2
        exact hm' n (by omega) (by omega)
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
        have hi' : good g b N x i := (mem_filter.mp hi).2
        exact hi' (e i) (le_refl _) (by unfold e; omega)
    have hle := (card_le_card hsub).trans (card_profileZeros x)
    rw [card_union_of_disjoint hdis, hA, card_image_of_injective _ he] at hle
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs, card_empty]
    exact Nat.zero_le _

/-- A consecutive block of r-g endpoints can share one profile. -/
theorem fit_block {r g b N : ℕ} (hg : 0 < g) (hr : g < r) (hb : r ≤ b+1)
    (t : ℕ) :
    ∃ x : Profile r, ∀ i : Fin N,
        t*(r-g) ≤ i.val → i.val < (t+1)*(r-g) → good g b N x i := by
  let A := Ico (b+t*(r-g)+1-g) (b+(t+1)*(r-g))
  have hA : A.card < r := by
    dsimp [A]
    rw [Nat.card_Ico, Nat.add_mul, Nat.one_mul]
    omega
  obtain ⟨x,hx⟩ := fit_zeros A hA
  refine ⟨x, ?_⟩
  intro i hi hu k hk hl
  rw [hx, mem_Ico]
  constructor <;> omega

theorem menu_exact {r g b N j : ℕ} (hg : 0 < g) (hr : g < r) (hb : r ≤ b+1)
    (hN : 0 < N) (hj : 0 < j) :
    (∃ T : Finset (Profile r), T.Nonempty ∧ T.card ≤ j ∧
        ∀ i : Fin N, ∃ x ∈ T, good g b N x i) ↔ N ≤ j*(r-g) := by
  constructor
  · rintro ⟨T, _, hc, hT⟩
    let W : Profile r → Finset (Fin N) := fun x => univ.filter (good g b N x)
    have hs : univ ⊆ T.biUnion W := by
      intro i _
      obtain ⟨x,hx,hi⟩ := hT i
      exact mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    calc
      N = (univ : Finset (Fin N)).card := by simp
      _ ≤ (T.biUnion W).card := card_le_card hs
      _ ≤ ∑ x ∈ T, (W x).card := card_biUnion_le
      _ ≤ ∑ _x ∈ T, (r-g) := sum_le_sum (fun x _ => good_card_le hg hr hb x)
      _ = T.card*(r-g) := by simp
      _ ≤ j*(r-g) := Nat.mul_le_mul_right _ hc
  · intro h
    have hw : 0 < r-g := Nat.sub_pos_of_lt hr
    let v : ℕ → Profile r :=
      fun t => Classical.choose (fit_block (N := N) hg hr hb t)
    have hp : 0 < min j N := lt_min hj hN
    refine ⟨(range (min j N)).image v, ?_, card_image_le.trans ?_, ?_⟩
    · exact (Finset.nonempty_range_iff.mpr hp.ne').image v
    · rw [card_range]
      exact min_le_left _ _
    · intro i
      let t := i.val / (r-g)
      have ht : t < j := (Nat.div_lt_iff_lt_mul hw).mpr (lt_of_lt_of_le i.isLt h)
      have htn : t < N := lt_of_le_of_lt (Nat.div_le_self _ _) i.isLt
      refine ⟨v t, mem_image_of_mem v (mem_range.mpr (lt_min ht htn)), ?_⟩
      apply Classical.choose_spec (fit_block (N := N) hg hr hb t) i
      · exact Nat.div_mul_le_self _ _
      · rw [Nat.mul_comm]
        exact Nat.lt_mul_div_succ _ hw

theorem finite_fails {r : ℕ} (hr : 0 < r) (T : Finset (Profile r)) :
    ∃ n, ∀ m ≥ n, ∀ x ∈ T, signal x m ≠ 0 := by
  let Z := T.biUnion profileZeros
  refine ⟨Z.sup id + 1, ?_⟩
  intro m hm x hx hzero
  have hZ : m ∈ Z :=
    mem_biUnion.mpr ⟨x,hx,(mem_profileZeros hr x m).mpr hzero⟩
  have hle : m ≤ Z.sup id := le_sup (f := id) hZ
  omega

end SpectralMenu
end
