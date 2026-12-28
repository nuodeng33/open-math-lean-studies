import FourBlocks

/-! A bound for two finite batches of sign tests. The reindexing
assumptions are equalities of sums of squares. No K3 geometry is imported. -/
noncomputable section
open Finset
open scoped Classical
namespace SignEnergy

variable {Ω : Type} [Fintype Ω]

def sqMass (c : Ω → ℝ) : ℝ := ∑ x, c x ^ 2

def base (A : Mask) (B : Finset Hue) : ℝ :=
  if parities A = B then 1 else 0

structure Samples (Ω : Type) [Fintype Ω] (D : ℕ) where
  c : Ω → Mask → ℝ
  v : Ω → Hue → Mask → ℝ
  u : Ω → Fin 19 → ℝ
  four : ∀ x, Tests (c x) (v x)
  separate : ∀ x, ∀ y : Fin 19 → ℝ, (∑ j, y j ^ 2) ≤ 1 →
    0 ≤ (D : ℝ) + ∑ j, u x j * y j
  origin : ∀ x, c x ∅ = D
  czero : ∀ x A, parities A ≠ ∅ → c x A = 0
  vzero : ∀ x j A, parities A ≠ {j} → v x j A = 0
  cfull : ∀ x A, parities A = ∅ → 1 ≤ c x A ^ 2
  vfull : ∀ x j A, parities A = {j} → 1 ≤ v x j A ^ 2
  exchange : ∀ (p : Cell) (A : Mask), p ∈ A →
    sqMass (fun x => c x A) = sqMass (fun x => v x p.1 (A.erase p))
  pair : ∀ A ∈ twoRows, ∀ j, sqMass (fun x => c x A) = sqMass (fun x => u x j)

variable {D : ℕ} (S : Samples Ω D)

def excess (A : Mask) :=
  sqMass (fun x => S.c x A) - (Fintype.card Ω:ℝ) * base A ∅

def excessV (j : Hue) (A : Mask) :=
  sqMass (fun x => S.v x j A) - (Fintype.card Ω:ℝ) * base A {j}

theorem excess_nil (A : Mask) (h : parities A ≠ ∅) : excess S A = 0 := by
  simp [excess,sqMass,base,h,fun x => S.czero x A h]

theorem excessV_nil (j : Hue) (A : Mask) (h : parities A ≠ {j}) :
    excessV S j A = 0 := by
  simp [excessV,sqMass,base,h,fun x => S.vzero x j A h]

theorem excess_ge (A : Mask) : 0 ≤ excess S A := by
  by_cases h : parities A = ∅
  · apply sub_nonneg.mpr
    have hh := sum_le_sum (s := univ) fun x _ => S.cfull x A h
    simpa [sqMass,base,h] using hh
  · exact le_of_eq (excess_nil S A h).symm

theorem excessV_ge (j : Hue) (A : Mask) : 0 ≤ excessV S j A := by
  by_cases h : parities A = {j}
  · apply sub_nonneg.mpr
    have hh := sum_le_sum (s := univ) fun x _ => S.vfull x j A h
    simpa [sqMass,base,h] using hh
  · exact le_of_eq (excessV_nil S j A h).symm

theorem shift_bound :
    (∑ A : Mask, (A.card : ℝ) * excess S A) ≤ 4 * ∑ j, ∑ B : Mask, excessV S j B := by
  apply weighted_shift _ _ (excessV_ge S)
  · intro j A h
    apply excessV_nil
    intro he
    have hx : j ∈ parities A := he.symm ▸ mem_singleton_self j
    rw [mem_parities,h,card_empty] at hx
    exact hx Even.zero
  · intro p A hp
    unfold excess excessV
    rw [S.exchange p A hp]
    simp only [base,erase_par A p hp,le_refl]

theorem pair_budget (A : Mask) (h : A ∈ twoRows) :
    excess S A ≤ (Fintype.card Ω:ℝ) * ((D:ℝ)^2 / 19 - 1) := by
  have h1 : (∑ j : Fin 19, sqMass (fun x => S.u x j)) ≤
      (Fintype.card Ω:ℝ) * (D:ℝ)^2 := by
    unfold sqMass
    rw [sum_comm]
    have hh := sum_le_sum (s := univ) (fun x _ => support_ball _ _ (S.separate x))
    simpa only [sum_const,nsmul_eq_mul,card_univ] using hh
  simp_rw [← S.pair A h] at h1
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at h1
  have hh := (mem_filter.mp h).2.1
  unfold excess
  rw [base,ite_eq_left hh,mul_one]
  push_cast at h1
  linarith

theorem some_pair : twoRows.Nonempty := by
  let a : Cell := (0,0)
  let b : Cell := (0,1)
  have h : a ≠ b := by decide
  refine ⟨{a,b}, mem_filter.mpr ⟨mem_univ _, ?_, by simp [h]⟩⟩
  ext j
  simp only [mem_parities,notMem_empty,iff_false,not_not]
  by_cases hj : j = 0
  · have he : row {a,b} j = {a,b} := by
      ext p
      simp only [row,mem_filter,mem_insert,mem_singleton]
      simp only [hj,a,b]
      grind
    rw [he]
    simp [h]
  · have he : row {a,b} j = ∅ := by
      ext p
      simp only [row,mem_filter,mem_insert,mem_singleton,notMem_empty,iff_false]
      simp only [a,b]
      grind
    rw [he,card_empty]
    exact Even.zero

theorem mass_bound :
    (∑ j, ∑ A, excessV S j A) + (Fintype.card Ω:ℝ) * 196608 ≤
      ∑ A, excess S A := by
  have hraw : (∑ j, ∑ A, sqMass (fun x => S.v x j A)) ≤
      ∑ A, sqMass (fun x => S.c x A) := by
    have h := sum_le_sum (s := univ) fun x _ => energy (S.four x)
    rw [sum_comm, sum_comm (f := fun x A => S.c x A ^ 2)] at h
    simp_rw [sum_comm (f := fun x A => S.v x _ A ^ 2)] at h
    exact h
  unfold excess excessV
  have hh (B : Finset Hue) : (∑ A : Mask, (Fintype.card Ω:ℝ) * base A B) =
      (Fintype.card Ω:ℝ) * 65536 := by
    rw [← mul_sum]
    exact congrArg ((Fintype.card Ω:ℝ) * ·) (base_count B)
  simp_rw [sum_sub_distrib,hh]
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  push_cast
  linarith

theorem bound_sq [Nonempty Ω] (S : Samples Ω D) :
    3735951 ≤ 39 * D ^ 2 := by
  let N := (Fintype.card Ω:ℝ)
  have hn : 0 < N := by unfold N; exact_mod_cast (Fintype.card_pos (α := Ω))
  have hzero : excess S ∅ = N * ((D:ℝ)^2-1) := by
    unfold excess sqMass base
    simp only [S.origin,empty_par,ite_true,sum_const,nsmul_eq_mul,card_univ]
    unfold N
    ring
  obtain ⟨A,hA⟩ := some_pair
  have hp := (excess_ge S A).trans (pair_budget S A hA)
  have hc := count_charge hp (excess_ge S) (fun B h => excess_nil S B h) (pair_budget S)
  rw [hzero] at hc
  have hm := mass_bound S
  have hh := shift_bound S
  have hu : N * 3735951 ≤ N * (39 * (D:ℝ)^2) := by
    unfold N at *
    linarith only [hc,hm,hh]
  have h₁ := le_of_mul_le_mul_left hu hn
  exact_mod_cast h₁

theorem odd_budget [Nonempty Ω] (S : Samples Ω D) (ho : D % 2 = 1) :
    311 ≤ D := by
  by_contra hl
  have ha : D ≤ 309 := by omega
  have hb := Nat.pow_le_pow_left ha 2
  have h := bound_sq S
  omega

theorem degree_two [Nonempty Ω] (S : Samples Ω D) (ho : D % 2 = 1)
    {d : ℕ} (hd : d = 1024 * D) : 318464 ≤ d := by
  have h := odd_budget S ho
  omega

end SignEnergy
