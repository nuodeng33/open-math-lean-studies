module

public import RankCompetition.NR01.GaleEightLive
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# A slope chart on the kernel
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Gale.Small

open RankCompetition.NR01.Odd Odd.Gon Transfer

variable {n m : ℕ} [NeZero n] {p : Pair n m}

theorem kernel_dim (p : Pair n m) (hn : 3 ≤ n) (hd : finrank ℝ p.dir ≤ 4) :
    finrank ℝ (kernel p) ≤ 2 := by
  have h := dim_map p.space p.image
  rw [p.image_space,hull_dim hn,← p.mass_dim hn] at h
  unfold kernel
  omega

omit [NeZero n] in
theorem plane (p : Pair n m) (hd : finrank ℝ (kernel p) ≤ 2) :
    ∃ x ∈ kernel p, ∃ y ∈ kernel p, ∀ q : Form m, q x = 0 → q y = 0 → Descends p q := by
  let K := kernel p
  let b := Module.finBasis ℝ K
  let atIndex (i : ℕ) : K := if hi : i < finrank ℝ K then b ⟨i,hi⟩ else 0
  refine ⟨(atIndex 0).val,(atIndex 0).property,(atIndex 1).val,(atIndex 1).property,?_⟩
  intro q h₀ h₁ z hz
  have he : q.comp K.subtype = 0 := by
    apply b.ext
    intro i
    have hi : atIndex i.val = b i := by simp [atIndex,i.isLt]
    rw [← hi]
    have hu : i.val = 0 ∨ i.val = 1 := by
      have hl : i.val < finrank ℝ (kernel p) := i.isLt
      omega
    rcases hu with hh|hh
    · rw [hh]
      exact h₀
    rw [hh]
    exact h₁
  exact DFunLike.congr_fun he (⟨z,hz⟩ : K)

structure Chart (p : Pair n m) where
  x : Label m → ℝ
  y : Label m → ℝ
  left : x ∈ kernel p
  right : y ∈ kernel p
  span : ∀ q : Form m, q x = 0 → q y = 0 → Descends p q
  live : ∀ k, x k ≠ 0
  order : Equiv.Perm (Label m)
  sorted : Monotone (fun k => y (order k) / x (order k))

theorem chart_exists (p : Pair n m) (hn : Viable n m) (hd : finrank ℝ p.dir ≤ 4) :
    Nonempty (Chart p) := by
  obtain ⟨u,hu,v,hv,hs⟩ := plane p (kernel_dim p (by have := hn.size; omega) hd)
  let bad (k : Label m) := -u k / v k
  obtain ⟨c,hc⟩ := (Set.finite_range bad).exists_notMem
  let x := u + c • v
  have hx (k : Label m) : x k ≠ 0 := by
    intro he
    change u k + c * v k = 0 at he
    by_cases hy : v k = 0
    · have hz := hs (LinearMap.proj k) (by change u k = 0;simpa [hy] using he) hy
      obtain ⟨z,hz',hk⟩ := coordinate_live p hn k
      exact hk (hz z hz')
    exact hc ⟨k,(div_eq_iff hy).mpr (by linarith)⟩
  let t := fun k => v k / x k
  refine ⟨⟨x,v,(kernel p).add_mem hu ((kernel p).smul_mem _ hv),hv,?_,hx,
    Tuple.sort t,Tuple.monotone_sort t⟩⟩
  intro q he hq
  exact hs q (by simpa [x,map_smul,hq] using he) hq

namespace Chart

variable (C : Chart p)

def slope (k : Label m) := C.y (C.order k) / C.x (C.order k)
def plus (k : Label m) : Bool := decide (0 < C.x (C.order k))
def value (k : Label m) (z : Label m → ℝ) := z (C.order k) / C.x (C.order k)
def entry (k : Label m) (j : Fin n) := p.H j (C.order k)

omit [NeZero n] in
theorem plus_pos {k : Label m} : C.plus k = true ↔ 0 < C.x (C.order k) := by
  simp [plus]

omit [NeZero n] in
theorem plus_neg {k : Label m} : C.plus k = false ↔ C.x (C.order k) < 0 := by
  simp only [plus,decide_eq_false_iff_not,not_lt]
  exact ⟨fun h => h.lt_of_ne (C.live _),fun h => h.le⟩

omit [NeZero n] in
theorem entry_nn (k : Label m) (i : Fin n) : 0 ≤ C.entry k i := p.h_nn _ _

end Chart

end RankCompetition.NR01.Gale.Small
