import CircuitIndex
import Mathlib.Algebra.Field.ZMod

/-! Derive the congruence statements from single-column observations.
The extra column can have arbitrary values on the ordinary tests. -/

namespace CircuitLabels
open Finset
noncomputable section

variable {I V : Type*} [Fintype I] [LinearOrder I] [AddCommGroup V]
    {f : Row I → V} {n p : ℕ} {g x : V} {a : Coeff I}

def degree (m : Row I) : ℕ := (univ.filter fun i => m.1 i ≠ i).card

def Separated (f : Row I → V) (p : ℕ) :=
  ∀ m, Valid m → ∃ test : V →+ ZMod p, test (f m) ≠ 0 ∧
    ∀ t, Valid t → t ≠ m → test (f t) ≠ 0 → degree m < degree t

def Available (f : Row I → V) (p : ℕ) (S : Finset I) (q : I → I → ZMod p) :=
  ∃ test : V →+ ZMod p, ∀ m, Valid m → test (f m) = weight m S q

def Marked (f : Row I → V) (p : ℕ) (g : V) :=
  (∃ trace : V →+ ZMod p, trace g = -1 ∧ ∀ m, Valid m → trace (f m) = 0) ∧
  ∀ S q, Centered S q → Available f p S q

theorem observed (test : V →+ ZMod p) (a : Coeff I) (f : Row I → V) :
    test (combine f a) = ∑ m, (a m : ZMod p) * test (f m) := by
  simp [combine,map_sum,map_zsmul,zsmul_eq_mul]

omit [Fintype I] [LinearOrder I] in
theorem multiple_zero (test : V →+ ZMod p) (x : V) :
    test ((p : ℤ) • x) = 0 := by
  simp

theorem separate (hs : Separated f p) (hp : p.Prime)
    (ha : Supported a) (he : combine f a = (p : ℤ) • x) : ∀ m, (p : ℤ) ∣ a m := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  by_contra! hn
  let U := univ.filter fun m => (a m : ZMod p) ≠ 0
  have ne : U.Nonempty := by
    obtain ⟨m,hm⟩ := hn
    exact ⟨m,mem_filter.mpr ⟨mem_univ _,fun z => hm ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp z)⟩⟩
  obtain ⟨m,hm,hmax⟩ := exists_max_image U degree ne
  have ha' := supported_mod ha p
  have hne := (mem_filter.mp hm).2
  obtain ⟨test,hit,higher⟩ := hs m (ha' m hne)
  have hh := observed test a f
  rw [he,multiple_zero,sum_eq_single m] at hh
  · exact mul_ne_zero hne hit hh.symm
  · intro t _ ht
    by_cases hz : (a t : ZMod p) = 0
    · rw [hz,zero_mul]
    have good := ha' t hz
    by_contra no
    have tr : test (f t) ≠ 0 := fun h => no (by rw [h,mul_zero])
    exact (higher t good ht tr).not_ge (hmax t (mem_filter.mpr ⟨mem_univ _,hz⟩))
  · simp

theorem read_table (ha : Supported a) {S : Finset I} {q : I → I → ZMod p}
    (test : V →+ ZMod p) (ht : ∀ m, Valid m → test (f m) = weight m S q) :
    test (combine f a) = table (fun m => (a m : ZMod p)) S q := by
  rw [observed]
  apply sum_congr rfl
  intro m _
  by_cases hn : a m = 0
  · simp [hn]
  · rw [ht m (ha m hn)]

theorem from_atoms (h : ∀ p : ℕ, p.Prime → p ∣ n → Marked f p g) :
    Coupled f n g := by
  classical
  intro p hp hd
  obtain ⟨⟨trace,tr,t0⟩,obs⟩ := h p hp hd
  let get (S : Finset I) (q : I → I → ZMod p) : V →+ ZMod p :=
    if hq : Centered S q then Classical.choose (obs S q hq) else 0
  refine ⟨fun S q => get S q g,?_⟩
  intro a z x ha he
  constructor
  · have ht : trace (combine f a) = 0 := by
      rw [observed]
      apply sum_eq_zero
      intro m _
      by_cases hn : a m = 0
      · simp [hn]
      · rw [t0 m (ha m hn),mul_zero]
    have hz := congrArg trace he
    rw [map_add,ht,map_zsmul,tr,multiple_zero] at hz
    simpa [zsmul_eq_mul] using hz
  · intro S q hq
    have hu : ∀ m, Valid m → get S q (f m) = weight m S q := by
      simp only [get,dite_eq_left hq]
      exact Classical.choose_spec (obs S q hq)
    have hz := congrArg (get S q) he
    rw [map_add,read_table ha _ hu,map_zsmul,zsmul_eq_mul,multiple_zero] at hz
    exact hz

end
end CircuitLabels
