import CircuitSaturate

/-! The class of the single extra generator has order exactly n. -/

namespace CircuitLabels
open Finset

variable {I V : Type*} [Fintype I] [LinearOrder I] [AddCommGroup V]
    {f : Row I → V} {n : ℕ} {g x : V} {r : I} {b : Coeff I}

theorem no_relation (hn : 0 < n) (hg : Good f n)
    {a : Coeff I} (ha : Supported a) (hz : combine f a = 0) :
    ∀ m, a m = 0 := by
  intro m
  obtain ⟨p,big,hp⟩ := Nat.exists_infinite_primes (n + (a m).natAbs + 1)
  have nd : ¬p ∣ n := fun e => by have := Nat.le_of_dvd hn e; omega
  have hd := hg p hp nd a 0 ha (by simpa using hz) m
  rw [←Int.natAbs_dvd_natAbs,Int.natAbs_natCast] at hd
  by_contra ne
  have hpos : 0 < (a m).natAbs := Int.natAbs_pos.mpr ne
  have := Nat.le_of_dvd hpos hd
  omega

theorem exact_order (hn : 0 < n) (hl : Lift f n g r b) (hg : Good f n) (z : ℤ) :
    Ordinary f (z • g) ↔ (n : ℤ) ∣ z := by
  constructor
  · rintro ⟨a,ha,he⟩
    have hz : combine f (fun m => z*b m + (-(n : ℤ))*a m) = 0 := by
      rw [linear,hl.2.2,he,neg_smul,smul_comm z,add_neg_cancel]
    have hh := no_relation hn hg (supported_linear hl.1 ha _ _) hz (pair r r)
    rw [hl.2.1,mul_one,neg_mul,←sub_eq_add_neg] at hh
    exact ⟨_,sub_eq_zero.mp hh⟩
  · rintro ⟨u,rfl⟩
    refine ⟨fun m => u*b m,?_,?_⟩
    · intro m ne
      exact hl.1 m (fun e => ne (by simp [e]))
    · rw [multiple,hl.2.2,mul_comm,mul_smul]

theorem cyclic [Module.IsTorsionFree ℤ V] (hn : 0 < n)
    (hl : Lift f n g r b) (hg : Good f n) (hj : Coupled f n g) :
    (∀ x, Saturation f x → ∃ z : ℤ, Ordinary f (x - z • g)) ∧
    (∀ z : ℤ, Ordinary f (z • g) ↔ (n : ℤ) ∣ z) ∧ Saturation f g := by
  refine ⟨?_,exact_order hn hl hg,⟨n,hn,b,hl.1,hl.2.2⟩⟩
  intro x hx
  obtain ⟨a,z,ha,_,he⟩ := saturates hl hg hj hx
  exact ⟨z,a,ha,eq_sub_iff_add_eq.mpr he⟩

theorem full_result [Module.IsTorsionFree ℤ V] (hn : 1 < n)
    (hl : Lift f n g r b) (hg : Good f n) (hj : Coupled f n g)
    (P : AddSubgroup V) (base : ∀ m, Valid m → f m ∈ P)
    (cycle : ∃ z ∈ P, Ordinary f (g-z)) :
    (∀ x, Saturation f x → x ∈ P) ∧
    (∀ x, Saturation f x → ∃ z : ℤ, Ordinary f (x-z • g)) ∧
    (∀ z : ℤ, Ordinary f (z • g) ↔ (n : ℤ) ∣ z) ∧ Saturation f g ∧ ¬Ordinary f g := by
  obtain ⟨all,ord,mem⟩ := cyclic (by omega : 0 < n) hl hg hj
  refine ⟨fun _ => actual hl hg hj P base cycle,all,ord,mem,?_⟩
  intro h
  have dvd := (ord 1).mp (by simpa using h)
  have dne : n ∣ 1 := Int.ofNat_dvd.mp (by simpa using dvd)
  exact (not_le.mpr hn) (Nat.le_of_dvd (by decide) dne)

end CircuitLabels
