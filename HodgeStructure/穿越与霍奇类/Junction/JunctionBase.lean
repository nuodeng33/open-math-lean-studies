import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

noncomputable section

namespace StarGlue

open Module

variable {K : Type*} [Field K] {I Z : Type*}

/-- Each leaf is a line, so its subspace is recorded by a proposition. -/
def Subrep (a : Z → (I → K) →ₗ[K] K) (b : Z → I → K)
    (W : Submodule K (I → K)) (L : Z → Prop) : Prop :=
  (∀ z v, v ∈ W → a z v ≠ 0 → L z) ∧ (∀ z, L z → b z ∈ W)

def SimpleStar (a : Z → (I → K) →ₗ[K] K) (b : Z → I → K) : Prop :=
  ∀ W L, Subrep a b W L →
    (W = ⊥ ∧ ∀ z, ¬ L z) ∨ (W = ⊤ ∧ ∀ z, L z)

variable [Fintype Z]

def Returns (a : Z → (I → K) →ₗ[K] K) (b : Z → I → K) : Prop :=
  (∀ z, a z (b z) = 0) ∧ (∀ v, ∑ z, a z v • b z = 0)

def Feasible (K : Type*) [Field K] (I Z : Type*) [Fintype Z] : Prop :=
  ∃ (a : Z → (I → K) →ₗ[K] K) (b : Z → I → K), Returns a b ∧ SimpleStar a b

variable {a : Z → (I → K) →ₗ[K] K} {b : Z → I → K}

omit [Fintype Z] in
theorem rows_live [Nonempty I] (h : SimpleStar a b) (z : Z) : a z ≠ 0 := by
  intro hz
  have hr : Subrep a b ⊤ (fun w => w ≠ z) := by
    refine ⟨?_, fun _ _ => Submodule.mem_top⟩
    rintro _ v _ hv rfl
    exact hv (by rw [hz]; rfl)
  rcases h _ _ hr with hf|ht
  · exact top_ne_bot hf.1
  · exact ht.2 z rfl

omit [Fintype Z] in
theorem cols_live [Nonempty I] (h : SimpleStar a b) (z : Z) : b z ≠ 0 := by
  intro hz
  have hr : Subrep a b ⊥ (fun w => w = z) := by
    constructor
    · intro w v hv hn
      rw [Submodule.mem_bot] at hv
      exact (hn (by rw [hv,map_zero])).elim
    · rintro _ rfl
      simpa only [Submodule.mem_bot] using hz
  rcases h _ _ hr with hf|ht
  · exact hf.2 z rfl
  · exact bot_ne_top ht.1

omit [Fintype Z] in
theorem joint_ker [Nonempty Z] (h : SimpleStar a b) :
    LinearMap.ker (LinearMap.pi a) = ⊥ := by
  have hr : Subrep a b (LinearMap.ker (LinearMap.pi a)) (fun _ => False) := by
    refine ⟨?_, fun _ hf => hf.elim⟩
    intro z v hv hn
    exact hn (congrFun (LinearMap.mem_ker.mp hv) z)
  rcases h _ _ hr with hf|ht
  · exact hf.1
  · exact (ht.2 (Classical.arbitrary Z)).elim

def collect (b : Z → I → K) : (Z → K) →ₗ[K] I → K where
  toFun x := ∑ z, x z • b z
  map_add' x y := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' r x := by simp only [Pi.smul_apply,smul_assoc,Finset.smul_sum,RingHom.id_apply]

theorem joint_range [Nonempty Z] (h : SimpleStar a b) :
    LinearMap.range (collect b) = ⊤ := by
  classical
  have hr : Subrep a b (LinearMap.range (collect b)) (fun _ => True) := by
    refine ⟨fun _ _ _ _ => trivial, ?_⟩
    intro z _
    refine ⟨Pi.single z 1, ?_⟩
    change ∑ w, (Pi.single z 1 : Z → K) w • b w = b z
    rw [Finset.sum_eq_single z]
    · simp
    · intro w _ hw
      simp [Pi.single_eq_of_ne hw]
    · simp
  rcases h _ _ hr with hf|ht
  · exact (hf.2 (Classical.arbitrary Z) trivial).elim
  · exact ht.1

theorem zero_comp (h : Returns a b) :
    LinearMap.range (LinearMap.pi a) ≤ LinearMap.ker (collect b) := by
  rw [LinearMap.range_le_ker_iff]
  exact LinearMap.ext h.2

theorem size_bound [Fintype I] [Nonempty Z]
    (hr : Returns a b) (hs : SimpleStar a b) :
    2 * Fintype.card I ≤ Fintype.card Z := by
  have hm := Submodule.finrank_mono (zero_comp hr)
  have ha := (LinearMap.pi a).finrank_range_add_finrank_ker
  have hb := (collect b).finrank_range_add_finrank_ker
  rw [joint_ker hs,finrank_bot,finrank_pi] at ha
  rw [joint_range hs,finrank_top,finrank_pi,finrank_pi] at hb
  omega

theorem centre_size [Fintype I] [Nonempty I] [Nonempty Z]
    (hr : Returns a b) (hs : SimpleStar a b) : 2 ≤ Fintype.card I := by
  classical
  by_contra! h
  let z := Classical.arbitrary Z
  obtain ⟨i,hi⟩ : ∃ i, b z i ≠ 0 := Function.ne_iff.mp (cols_live hs z)
  have eqi (k : I) : k = i := by
    by_contra hn
    have hx := Fintype.one_lt_card_iff.mpr ⟨k,i,hn⟩
    omega
  apply rows_live hs z
  apply LinearMap.ext
  intro v
  have he : v = (v i / b z i) • b z := by
    funext k
    conv_lhs => rw [eqi k]
    simp [Pi.smul_apply,eqi k,hi]
  rw [he,map_smul,hr.1 z,smul_zero]
  rfl

end StarGlue
