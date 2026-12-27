module

public import FixedXC.BucketStar
public import FixedXC.BucketChart
public import FixedXC.Label
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.Sigma

/-!
Assign a disjoint bucket to each position of a finite Ramsey witness.
A common colour under single-slot substitutions fixes the linear map
and leaves many distinct candidate rows in each central position.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace FixedXC.Power

open Function

variable {n m r k N M : ℕ}

/-- A bucket not containing the varied slot is unchanged. -/
private theorem freeze {C : Chart r m N} {P R : Fin N → Row r}
    (hP : Chart.Valid C P) (i : Fin m)
    (h : ∀ j, j ≠ Chart.position C i → R j = P j) : Chart.Compatible C P R := by
  have hi := hP.1
  constructor
  · intro j
    apply h
    apply hi.ne
    intro h'
    have hh : j.val = Chart.size C + i.val := congrArg Fin.val h'
    omega
  · intro j
    apply h
    apply hi.ne
    intro h'
    have hh : Chart.size C + m + 2 * j.val = Chart.size C + i.val := congrArg Fin.val h'
    omega

/-- Replace one central point. -/
private theorem local_rapid {C : Chart r m N} {P R : Fin N → Row r}
    (hP : Chart.Valid C P) (hR : Chart.Valid C R) (i : Fin m)
    (h : ∀ j, j ≠ Chart.position C i → R j = P j) :
    Rapid 2 (update (fun j ↦ Chart.transform C P (P (Chart.position C j))) i
      (Chart.transform C P (R (Chart.position C i)))) := by
  have hinj : Injective (Chart.position C) := hP.1.comp (Thinning.middle _).injective
  have he : update (fun j ↦ Chart.transform C P (P (Chart.position C j))) i
      (Chart.transform C P (R (Chart.position C i))) =
      fun k ↦ Chart.transform C P (R (Chart.position C k)) := by
    funext j
    by_cases hj : j = i
    · simp [hj]
    rw [update_of_ne hj, h _ (hinj.ne hj)]
  rw [he]
  exact hR.compatible_rapid (freeze hP i h)

/-- Uniformly many single-slot replacements in every central position. -/
theorem raw_rows (hN : pooledBound r m ≤ N)
    (hM : N * Fintype.card (Chart r m N) * k < M)
    (hn : N * M ≤ n) (P : Fin n → Row r) :
    ∃ (s : ℕ) (_ : s ≤ r) (e : Grid m k ↪ Fin n)
      (A : Fin m → Fin k → Row s) (B : Fin m → Row s),
      (∀ i l, Rapid 2 (update B i (A i l))) ∧
      ∀ w : Row r, ∃ c : Row s, ∀ i l, eval (P (e (i,l))) w = eval (A i l) c := by
  let pick : Grid N M ↪ Fin n := finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb hn)
  let F (x : Fin N → Fin M) (i : Fin N) := P (pick (i,x i))
  choose f hf using fun x ↦ Chart.select hN (F x)
  obtain ⟨x,u,hu⟩ := star f hM
  let C := f x
  let pos := Chart.position C
  let V := F x
  let W (i : Fin m) (l : Fin k) := F (update x (pos i) (u (pos i) l))
  have hV : Chart.Valid C V := hf x
  have hW (i l) : Chart.Valid C (W i l) := by
    have h := hf (update x (pos i) (u (pos i) l))
    rw [hu] at h
    exact h
  have eq (i l) (j) (hj : j ≠ pos i) : W i l j = V j := by
    simp [W,V,F,update_of_ne hj]
  have ip : Injective pos := hV.1.comp (Thinning.middle _).injective
  let inj (p : Grid m k) : Grid N M := (pos p.1,u (pos p.1) p.2)
  have hi : Injective inj := by
    rintro ⟨i,l⟩ ⟨j,a⟩ he
    have h : i = j := ip (congrArg Prod.fst he)
    subst j
    exact Prod.ext rfl ((u (pos i)).injective (congrArg Prod.snd he))
  let e := (⟨inj,hi⟩ : Grid m k ↪ Grid N M).trans pick
  let A (i l) := Chart.transform C V (W i l (pos i))
  let B (i) := Chart.transform C V (V (pos i))
  refine ⟨Chart.size C,Chart.size_le C,e,A,B,
    fun i l ↦ local_rapid hV (hW i l) i (eq i l),fun w ↦ ?_⟩
  obtain ⟨c,hc⟩ := hV.transfer w
  refine ⟨c,fun i l ↦ ?_⟩
  have he : P (e (i,l)) = W i l (pos i) := by
    simp only [W,F,update_self]
    rfl
  rw [he]
  exact hc _ (hW i l) (freeze hV i (eq i l)) i

end FixedXC.Power
