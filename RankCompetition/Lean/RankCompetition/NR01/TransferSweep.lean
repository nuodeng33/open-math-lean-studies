module

public import RankCompetition.NR01.TransferLiftChart

/-! Every lifted slack column can be tested simultaneously with
both signs of an objective, using the same finite set of images. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Module Real
open scoped Classical

namespace RankCompetition.NR01.Transfer.Fibers
open RankCompetition.NR01.Odd Odd.Gon

variable {n : ℕ}

def vanishes (v : Fin n → ℝ) (i : Fin n) :=
  ∀ j, column i.rev j = 0 → v j = 0

def Sweep (V : Finset (Fin n → ℝ)) (W : Finset (Fin n)) :=
  ∀ i ∈ W, ∀ ψ : Module.Dual ℝ (Fin n → ℝ), ψ (column i.rev) = 0 →
    ∃ v ∈ V, 0 ≤ ψ v ∧ vanishes v i

variable {I J : Type*} {A : Map n I} {B : Map n J}
  {L : Submodule ℝ (Fin n → ℝ)}
  {V U : Finset (Fin n → ℝ)} {W : Finset (Fin n)}

lemma sweep_pair [NeZero n] (hn : 3 ≤ n) (ha : Positive A) (hb : Positive B)
    (hA : Chart A L V) (hB : Chart B L U)
    (h : ∀ i ∈ W, ∃ x y, (∀ k, 0 ≤ x k) ∧ (∀ k, 0 ≤ y k) ∧
      A x + B y = column i.rev ∧ A x ∈ L ∧ B y ∈ L) : Sweep (V ∪ U) W := by
  intro i hi ψ hψ
  obtain ⟨x,y,hx,hy,he,hu,hv⟩ := h i hi
  have hz (j) (hj : column i.rev j = 0) : A x j = 0 ∧ B y j = 0 :=
    (add_eq_zero_iff_of_nonneg (ha x hx j) (hb y hy j)).mp ((congrFun he j).trans hj)
  rw [← he,map_add] at hψ
  by_cases hp : A x ≠ 0 ∧ 0 ≤ ψ (A x)
  · obtain ⟨v,hv,hp,ht⟩ := hA _ hx hp.1 hu _ hp.2
    exact ⟨v,mem_union_left _ hv,hp,fun j hj => ht j (hz j hj).1⟩
  have hne : B y ≠ 0 := by
    intro hz'
    rw [hz',map_zero,add_zero] at hψ
    apply hp
    refine ⟨?_,hψ.ge⟩
    intro hx'
    rw [hx',hz',add_zero] at he
    have hm := congrArg (mass n) he
    rw [map_zero,mass_column hn] at hm
    exact zero_ne_one hm
  have hq : 0 ≤ ψ (B y) := by
    by_cases hx' : A x = 0
    · rw [hx',map_zero,zero_add] at hψ
      exact hψ.ge
    exact le_of_not_gt (fun hh => hp ⟨hx',by linarith⟩)
  obtain ⟨v,hv,hp,ht⟩ := hB _ hy hne hv _ hq
  exact ⟨v,mem_union_right _ hv,hp,fun j hj => ht j (hz j hj).2⟩

abbrev Functional (n : ℕ) := Module.Dual ℝ (Fin n → ℝ)

structure Test (f : Fin n → ℝ) (φ : Functional n) : Prop where
  value : φ f = 1
  zero : ∀ x ∈ hull n, φ x = 0

variable {f : Fin n → ℝ} {φ : Functional n}

lemma test_exists (hf : f ∉ hull n) : ∃ φ, Test f φ := by
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff] at hf
  push Not at hf
  obtain ⟨ψ,hψ,hne⟩ := hf
  refine ⟨(ψ f)⁻¹ • ψ,by simp [hne],?_⟩
  intro x hx
  simp [((hull n).mem_dualAnnihilator ψ).mp hψ _ hx]

def band (f : Fin n → ℝ) (φ : Functional n) :=
  (hull n).comap (LinearMap.id - φ.smulRight f)

lemma Test.band_mem (h : Test f φ) {v : Fin n → ℝ} {t : ℝ}
    (hv : v - t • f ∈ hull n) : v ∈ band f φ := by
  have ht := h.zero _ hv
  rw [map_sub,map_smul,h.value,smul_eq_mul,mul_one,sub_eq_zero] at ht
  change v - φ v • f ∈ hull n
  rwa [ht]

lemma Test.negate (h : Test f φ) : Test (-f) (-φ) :=
  ⟨by simp [h.value],fun _ hu => by simp [h.zero _ hu]⟩

lemma band_negate (f : Fin n → ℝ) (φ : Functional n) : band (-f) (-φ) = band f φ := by
  ext z
  change z - (-φ z) • (-f) ∈ hull n ↔ z - φ z • f ∈ hull n
  simp

end RankCompetition.NR01.Transfer.Fibers
