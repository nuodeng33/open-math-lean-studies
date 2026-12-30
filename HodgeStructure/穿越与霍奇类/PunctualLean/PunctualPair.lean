import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.Nilpotent.Defs

/-! A pair of unipotent matrices with difference of rank at most one
is trivial whenever the pair acts completely reducibly. The proof uses
only the splitting of one of two concrete joint invariant subspaces. -/

namespace Punctual

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

def Stable (a : Module.End F V) (W : Submodule F V) : Prop :=
  ∀ x ∈ W, a x ∈ W

def SemisimplePair (a b : Module.End F V) : Prop :=
  ∀ W : Submodule F V, Stable a W → Stable b W →
    ∃ L : Submodule F V, IsCompl W L ∧ Stable a L ∧ Stable b L

theorem stable_sub_one {a : Module.End F V} {W : Submodule F V} :
    Stable (a - 1) W ↔ Stable a W := by
  constructor
  · intro h x hx
    have t := W.add_mem (h x hx) hx
    rwa [LinearMap.sub_apply, one_apply_eq_self, sub_add_cancel] at t
  · intro h x hx
    exact W.sub_mem (h x hx) hx

theorem semisimple_sub_one {a b : Module.End F V} (h : SemisimplePair a b) :
    SemisimplePair (a - 1) (b - 1) := by
  intro W ha hb
  obtain ⟨L, hL, haL, hbL⟩ := h W (stable_sub_one.mp ha) (stable_sub_one.mp hb)
  exact ⟨L, hL, stable_sub_one.mpr haL, stable_sub_one.mpr hbL⟩

theorem decompose {W L : Submodule F V} (h : IsCompl W L) (x : V) :
    ∃ y ∈ W, ∃ z ∈ L, y + z = x :=
  Submodule.mem_sup.mp (by rw [h.sup_eq_top]; exact Submodule.mem_top)

/-- A split fixed subrepresentation is disjoint from the image of T - 1.
The operator may have a nontrivial unipotent part on the complement. -/
theorem fixed_disjoint_range {T : Module.End F V} {W L : Submodule F V}
    (h : IsCompl W L) (hs : Stable T L) (hf : ∀ x ∈ W, T x = x) :
    Disjoint W (LinearMap.range (T - 1)) := by
  apply Submodule.disjoint_def.mpr
  intro x hx hx'
  obtain ⟨y, rfl⟩ := LinearMap.mem_range.mp hx'
  obtain ⟨u, hu, v, hv, rfl⟩ := decompose h y
  apply Submodule.disjoint_def.mp h.disjoint _ hx
  rw [map_add, LinearMap.sub_apply, one_apply_eq_self, hf u hu, sub_self, zero_add]
  exact stable_sub_one.mpr hs v hv

theorem nilpotent_of_range_split {a : Module.End F V}
    (ha : IsNilpotent a) {L : Submodule F V}
    (h : IsCompl (LinearMap.range a) L) (hs : Stable a L) :
    a = 0 := by
  have many : ∀ n : ℕ, ∀ w ∈ LinearMap.range a, ∃ y, (a ^ n) y = w := by
    intro n
    induction n with
    | zero =>
      intro w _
      exact ⟨w, by rw [pow_zero, one_apply_eq_self]⟩
    | succ n ih =>
      intro w hw
      obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hw
      obtain ⟨u, hu, v, hv, rfl⟩ := decompose h x
      obtain ⟨y, hy⟩ := ih u hu
      have hv0 := Submodule.disjoint_def.mp h.disjoint _ (a.mem_range_self v) (hs v hv)
      exact ⟨y, by rw [pow_succ', mul_apply_eq_comp, hy, map_add, hv0, add_zero]⟩
  obtain ⟨m, hm⟩ := ha
  apply LinearMap.ext
  intro x
  obtain ⟨y, hy⟩ := many m _ (a.mem_range_self x)
  rw [hm] at hy
  exact hy.symm

theorem nilpotent_of_ker_split {a : Module.End F V}
    (ha : IsNilpotent a) {L : Submodule F V}
    (h : IsCompl (LinearMap.ker a) L) (hs : Stable a L) :
    a = 0 := by
  have back : ∀ n : ℕ, ∀ x ∈ L, (a ^ n) x = 0 → x = 0 := by
    intro n
    induction n with
    | zero =>
      intro x _ hx
      rwa [pow_zero, one_apply_eq_self] at hx
    | succ n ih =>
      intro x hx hax
      rw [pow_succ, mul_apply_eq_comp] at hax
      exact Submodule.disjoint_def.mp h.disjoint _
        (LinearMap.mem_ker.mpr (ih _ (hs x hx) hax)) hx
  obtain ⟨m, hm⟩ := ha
  apply LinearMap.ext
  intro x
  obtain ⟨u, hu, v, hv, rfl⟩ := decompose h x
  rw [back m v hv (by rw [hm]; rfl), add_zero]
  exact LinearMap.mem_ker.mp hu

/-- Either the perturbation line lies in the old image, or it is
transverse, in which case the new kernel lies in the old kernel. -/
theorem rank_one_dichotomy [FiniteDimensional F V] {a b : Module.End F V}
    (h : Module.finrank F (LinearMap.range (b - a)) ≤ 1) :
    LinearMap.range b ≤ LinearMap.range a ∨ LinearMap.ker b ≤ LinearMap.ker a := by
  obtain ⟨u, hu⟩ := finrank_le_one_iff.mp h
  have line (x : V) : ∃ c : F, c • (u : V) = b x - a x := by
    obtain ⟨c, hc⟩ := hu ⟨(b - a) x, (b - a).mem_range_self x⟩
    exact ⟨c, congrArg Subtype.val hc⟩
  by_cases hin : (u : V) ∈ LinearMap.range a
  · left
    intro y hy
    obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hy
    obtain ⟨c, hc⟩ := line x
    exact sub_eq_iff_eq_add.mp hc.symm ▸
      (LinearMap.range a).add_mem ((LinearMap.range a).smul_mem c hin) (a.mem_range_self x)
  · right
    intro x hx
    obtain ⟨c, hc⟩ := line x
    rw [LinearMap.mem_ker.mp hx, zero_sub] at hc
    have ht : c • (u : V) ∈ LinearMap.range a := by
      rw [hc]
      exact (LinearMap.range a).neg_mem (a.mem_range_self x)
    have hc0 : c = 0 := by
      by_contra hne
      exact hin (((LinearMap.range a).smul_mem_iff hne).mp ht)
    rw [hc0, zero_smul] at hc
    exact LinearMap.mem_ker.mpr (neg_eq_zero.mp hc.symm)

theorem nilpotent_pair_trivial [FiniteDimensional F V] {a b : Module.End F V}
    (ha : IsNilpotent a) (hb : IsNilpotent b)
    (hr : Module.finrank F (LinearMap.range (b - a)) ≤ 1)
    (hs : SemisimplePair a b) : a = 0 ∧ b = 0 := by
  rcases rank_one_dichotomy hr with h | h
  · obtain ⟨L, hL, hLa, _⟩ := hs (LinearMap.range a)
      (fun x _ => a.mem_range_self x) (fun x _ => h (b.mem_range_self x))
    have h0 := nilpotent_of_range_split ha hL hLa
    refine ⟨h0, LinearMap.ext fun x => ?_⟩
    obtain ⟨y, hy⟩ := LinearMap.mem_range.mp (h (b.mem_range_self x))
    rw [h0] at hy
    exact hy.symm
  · obtain ⟨L, hL, _, hLb⟩ := hs (LinearMap.ker b)
      (fun x hx => by rw [LinearMap.mem_ker.mp (h hx)]; exact (LinearMap.ker b).zero_mem)
      (fun x hx => by rw [LinearMap.mem_ker.mp hx]; exact (LinearMap.ker b).zero_mem)
    have h0 := nilpotent_of_ker_split hb hL hLb
    refine ⟨LinearMap.ext fun x => ?_, h0⟩
    exact LinearMap.mem_ker.mp (h (LinearMap.mem_ker.mpr (by rw [h0]; rfl)))

theorem unipotent_pair_trivial [FiniteDimensional F V] {A B : Module.End F V}
    (ha : IsNilpotent (A - 1)) (hb : IsNilpotent (B - 1))
    (hr : Module.finrank F (LinearMap.range (B - A)) ≤ 1)
    (hs : SemisimplePair A B) : A = 1 ∧ B = 1 := by
  obtain ⟨hA, hB⟩ := nilpotent_pair_trivial ha hb
    (by rwa [sub_sub_sub_cancel_right]) (semisimple_sub_one hs)
  exact ⟨sub_eq_zero.mp hA, sub_eq_zero.mp hB⟩

end Punctual
