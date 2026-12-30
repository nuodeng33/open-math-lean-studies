import SheetsOrder

namespace IntegralSheets
open Matrix Finset
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {L : Submodule ℤ (ι → ℤ)} {S : Submodule ℤ (Tab ι)}
variable {A : Tab ι} {k d : ℕ}

omit [Fintype ι] [DecidableEq ι] in
theorem bounded (hd : 0 < d) (h : d ≤ k) :
    exactly L d ≤ payable L k := by
  refine Submodule.span_le.mpr ?_
  rintro M ⟨t,v,ht,hv,rfl⟩
  exact Submodule.subset_span ⟨t,v,Nat.pos_of_dvd_of_pos ht hd,
    (Nat.le_of_dvd hd ht).trans h,hv,rfl⟩

omit [Fintype ι] [DecidableEq ι] in
theorem combine {a b : ℕ} (hab : a.Coprime b)
    (ha : (a : ℤ) • A ∈ S) (hb : (b : ℤ) • A ∈ S) : A ∈ S := by
  obtain ⟨x,y,h⟩ := hab.isCoprime
  have ht := S.add_mem (S.smul_mem x ha) (S.smul_mem y hb)
  rwa [←mul_smul,←mul_smul,←add_smul,h,one_smul] at ht

omit [DecidableEq ι] in
theorem cut {a b : ℕ} (hb : 0 < b) (h : A ∈ exactly L (a*b)) :
    (a : ℤ) • A ∈ exactly L b := by
  apply (exact_level hb _).mpr
  refine ⟨(plane L).smul_mem _ (inside _ _ h),?_⟩
  rw [←mul_smul, ← Nat.cast_mul, mul_comm b a]
  exact cap h

omit [DecidableEq ι] in
theorem separate (hk : 0 < k) (d : ℕ) :
    0 < d → limited k d → exactly L d ≤ payable L k := by
  induction d using Nat.recOnPosPrimePosCoprime with
  | prime_pow p n hp hn =>
    intro h hh
    exact bounded h (hh p n hp hn (dvd_refl _))
  | zero => intro h; exact False.elim ((lt_irrefl _) h)
  | one => intro h _; exact bounded h hk
  | coprime a b ha hb hcop ih ij =>
    intro _ hr C hc
    have hA : limited k a := fun p e hp he hd =>
      hr p e hp he (dvd_trans hd (dvd_mul_right a b))
    have hB : limited k b := fun p e hp he hd =>
      hr p e hp he (dvd_trans hd (dvd_mul_left b a))
    have hpa : 0 < a := lt_trans Nat.zero_lt_one ha
    have hpb : 0 < b := lt_trans Nat.zero_lt_one hb
    refine combine hcop (ij hpb hB (cut hpb hc)) (ih hpa hA (cut hpa ?_))
    rwa [mul_comm]

end
end IntegralSheets
