import JetInput
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.Group.Submonoid.Membership

/-! The actual degree-d, degree-d and degree-(s-d) period test suffices. -/
namespace SecondJet

variable {ι R S K : Type*} [CommRing R] [CommRing S] [Field K]
  [Algebra K S] [Algebra K R] {d s : ℕ} {t : TraceData K S R d s}

theorem word (V : Set S) (x : S) (hx : x ∈ Submonoid.closure V) :
    ∃ l : List S, (∀ a ∈ l, a ∈ V) ∧ l.prod = x := by
  induction hx using Submonoid.closure_induction with
  | mem a ha => exact ⟨[a], by simpa, by simp⟩
  | one => exact ⟨[], by simp, by simp⟩
  | mul a b _ _ ha hb =>
    obtain ⟨l, hl, hla⟩ := ha
    obtain ⟨r, hr, hrb⟩ := hb
    refine ⟨l ++ r, ?_, by rw [List.prod_append, hla, hrb]⟩
    intro c hc
    exact (List.mem_append.mp hc).elim (hl c) (hr c)

theorem byWords (V : Set S) (gen : Algebra.adjoin K V = ⊤)
    (L : S →ₗ[K] K) (hw : ∀ l : List S, (∀ a ∈ l, a ∈ V) → L l.prod = 0) :
    ∀ p : S, L p = 0 := by
  have le : Submodule.span K (Submonoid.closure V : Set S) ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    intro x hx
    obtain ⟨l, hl, rfl⟩ := word V _ hx
    exact LinearMap.mem_ker.mpr (hw l hl)
  rw [← Algebra.adjoin_eq_span, gen] at le
  exact fun p ↦ LinearMap.mem_ker.mp (le (show p ∈ (⊤ : Subalgebra K S).toSubmodule from
    (show p ∈ (⊤ : Subalgebra K S) by simp)))

theorem wordDegree (t : TraceData K S R d s) (one : t.hom 0 1)
    (l : List S) (hl : ∀ a ∈ l, t.hom 1 a) : t.hom l.length l.prod := by
  induction l with
  | nil => exact one
  | cons a l ih =>
    rw [List.prod_cons, List.length_cons, add_comm]
    exact t.mul _ _ _ _ (hl _ List.mem_cons_self) (ih fun b hb ↦ hl b (List.mem_cons_of_mem _ hb))

namespace JetInput

variable [Fintype ι] [DecidableEq ι] (u : JetInput t ι)

def Passes (t : TraceData K S R d s) : Prop :=
  ∀ a b c, t.hom d a → t.hom d b → t.hom (s-d) c →
    t.π a = 0 → t.π b = 0 → t.π c = 0 → t.M (a*b*c) = 0

theorem splitWord (one : t.hom 0 1) (dd : 2 ≤ d) (range : d + (d-2) ≤ s)
    (van : Passes t) (i : ι) (hi : u.e i + 1 < d) (j k : ι)
    (l : List S) (hl : ∀ a ∈ l, t.hom 1 a) :
    t.M (u.h i * u.h j * (l.prod * u.h k)) = 0 := by
  by_cases he : (u.e i + u.e j) + (l.length + u.e k) = s + d
  · let p := d - u.e j
    let r := d - u.e k
    let af := l.take p
    let bf := (l.drop p).take r
    let cf := (l.drop p).drop r
    have hj := u.bd j
    have hk := u.bd k
    have ha : u.e j + af.length = d := by
      simp only [af, List.length_take, p]
      omega
    have hb : u.e k + bf.length = d := by
      simp only [bf, List.length_take, List.length_drop, p, r]
      omega
    have hc : u.e i + cf.length = s-d := by
      simp only [cf, List.length_drop, p, r]
      omega
    have hl' : l.prod = af.prod * (bf.prod * cf.prod) := by
      dsimp [af, bf, cf]
      rw [List.prod_take_mul_prod_drop, List.prod_take_mul_prod_drop]
    rw [hl']
    convert van (u.h j * af.prod) (u.h k * bf.prod) (u.h i * cf.prod)
      (Eq.mp (congrArg (fun z ↦ t.hom z (u.h j * af.prod)) ha) <| t.mul _ _ _ _ (u.homog j)
        (wordDegree t one af fun a h ↦ hl a (List.mem_of_mem_take h)))
      (Eq.mp (congrArg (fun z ↦ t.hom z (u.h k * bf.prod)) hb) <| t.mul _ _ _ _ (u.homog k)
        (wordDegree t one bf fun a h ↦ hl a (List.mem_of_mem_drop (List.mem_of_mem_take h))))
      (Eq.mp (congrArg (fun z ↦ t.hom z (u.h i * cf.prod)) hc) <| t.mul _ _ _ _ (u.homog i)
        (wordDegree t one cf fun a h ↦ hl a (List.mem_of_mem_drop (List.mem_of_mem_drop h))))
      (by rw [map_mul t.π, u.zero, zero_mul]) (by rw [map_mul t.π, u.zero, zero_mul])
      (by rw [map_mul t.π, u.zero, zero_mul]) using 2
    ac_rfl
  · exact t.support _ _ (t.mul _ _ _ _ (t.mul _ _ _ _ (u.homog i) (u.homog j))
      (t.mul _ _ _ _ (wordDegree t one l hl) (u.homog k))) he

theorem fromPeriods (one : t.hom 0 1) (dd : 2 ≤ d) (range : d + (d-2) ≤ s)
    (gen : Algebra.adjoin K {a : S | t.hom 1 a} = ⊤)
    (ker : ∀ p, t.π p = 0 → p ∈ Ideal.span (Set.range u.h))
    (van : Passes t) : u.F ∈ (Ideal.span (Set.range u.h)) ^ 2 := by
  apply u.secondPole _ ker
  intro i hi j P hp
  obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp (ker P hp)
  rw [Finset.mul_sum, map_sum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  let T := (t.M.comp (LinearMap.mul K S (u.h i * u.h j))).comp (LinearMap.mul K S (u.h k))
  have hv : ∀ p : S, T p = 0 := by
    apply byWords _ gen
    intro l hl
    change t.M (u.h i * u.h j * (u.h k * l.prod)) = 0
    rw [mul_comm (u.h k)]
    exact u.splitWord one dd range van i hi j k l hl
  rw [mul_comm (c k)]
  exact hv (c k)

end JetInput
end SecondJet
