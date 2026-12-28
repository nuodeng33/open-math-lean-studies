import MixedTest
import Mathlib.Data.Finset.Max
import Mathlib.RingTheory.Nilpotent.Basic

/-! Mixed products with additional unconstrained local parameters. -/

namespace MixedTest
noncomputable section

open Polynomial TrivSqZeroExt
set_option autoImplicit false

variable {K B : Type} [Field K] [CommRing B] [Algebra K B]

/-- Prefixes of a surviving product by nonunits are linearly independent. -/
theorem independent_prefixes {l : ℕ} (p : B →ₐ[K] K) (unit : ∀ b, IsUnit b ↔ p b ≠ 0)
    (a : B) (v : Fin l → B) (hv : ∀ i, p (v i) = 0) (nz : a * ∏ i, v i ≠ 0) :
    LinearIndependent K (fun j : Fin (l+1) => a * ∏ i : Fin l with i.val < j.val, v i) := by
  classical
  let L := fun j : Fin (l+1) => Finset.univ.filter (fun i : Fin l => i.val < j.val)
  let y := fun j => a * ∏ i ∈ L j, v i
  have survives (j : Fin (l+1)) : y j ≠ 0 := by
    intro he
    apply nz
    have s := Finset.subset_univ (L j)
    rw [← Finset.prod_sdiff (f := v) s, mul_comm (∏ i ∈ Finset.univ \ L j, v i),
      ← mul_assoc]
    exact (congrArg (fun z => z * ∏ i ∈ Finset.univ \ L j, v i) he).trans (zero_mul _)
  have step {i j : Fin (l+1)} (h : i < j) :
      ∃ b : B, y j = y i * b ∧ p b = 0 := by
    have sub : L i ⊆ L j := fun _ ht => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, lt_trans (Finset.mem_filter.mp ht).2 h⟩
    let t : Fin l := ⟨i.val, by omega⟩
    have ht : t ∈ L j \ L i := by
      simp only [L, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨h, lt_irrefl _⟩
    refine ⟨∏ z ∈ L j \ L i, v z, ?_, ?_⟩
    · unfold y
      rw [mul_assoc, mul_comm (∏ z ∈ L i, v z), Finset.prod_sdiff sub]
    · rw [map_prod]
      exact Finset.prod_eq_zero ht (hv t)
  change LinearIndependent K y
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  by_contra hn
  let S := Finset.univ.filter (fun i => g i ≠ 0)
  have hS : S.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩⟩
  let i := S.min' hS
  have hi : g i ≠ 0 := (Finset.mem_filter.mp (S.min'_mem hS)).2
  have factor (k : Fin (l+1)) :
      ∃ b : B, y i * b = g k • y k ∧ p b = if k = i then g i else 0 := by
    rcases lt_trichotomy k i with lt | rfl | gt
    · have hk : g k = 0 := by
        by_contra ne
        exact (not_le.mpr lt) (S.min'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne⟩))
      exact ⟨0, by rw [hk,zero_smul,mul_zero], by rw [ite_eq_right lt.ne,map_zero]⟩
    · exact ⟨algebraMap K B (g i), by rw [Algebra.smul_def, mul_comm],
        by rw [ite_eq_left rfl, p.commutes]; rfl⟩
    · obtain ⟨b, hb, hpb⟩ := step gt
      exact ⟨g k • b, by rw [hb,mul_smul_comm], by rw [ite_eq_right gt.ne',map_smul,hpb,smul_zero]⟩
  choose b hb hpb using factor
  have hu : IsUnit (∑ k, b k) := by
    rw [unit, map_sum]
    simpa only [hpb, Fintype.sum_ite_eq'] using hi
  have z : y i * ∑ k, b k = 0 := by
    rw [Finset.mul_sum]
    simpa only [hb] using hg
  exact survives i (hu.mul_left_eq_zero.mp z)

/-- One mixed monomial with k independent square-zero slots and l
additional factors in the maximal ideal forces dimension 2^k * (l+1). -/
theorem smooth_lower [Module.Finite K B] {k l : ℕ} (p : B →ₐ[K] K)
    (unit : ∀ b, IsUnit b ↔ p b ≠ 0)
    (u : Fin k → B) (v : Fin l → B) (sq : ∀ i, u i * u i = 0)
    (hv : ∀ i, p (v i) = 0) (nz : (∏ i, u i) * ∏ i, v i ≠ 0) :
    2^k * (l+1) ≤ Module.finrank K B := by
  let w := fun j : Fin (l+1) => ∏ i : Fin l with i.val < j.val, v i
  simpa only [Fintype.card_fin] using
    mixed_lower u w sq (independent_prefixes p unit _ v hv nz)

/-- A single additional variable suffices in a shortest test. -/
def smoothSizes (K : Type) [Field K] (k l : ℕ) : Set ℕ :=
  {d | ∃ (A : Type) (_ : CommRing A) (_ : Algebra K A),
    Module.Finite K A ∧ Module.finrank K A = d ∧
    ∃ (p : A →ₐ[K] K), (∀ a, IsUnit a ↔ p a ≠ 0) ∧
    ∃ (u : Fin k → A) (z : A), (∀ i, u i * u i = 0) ∧ p z = 0 ∧
      (∏ i, u i) * z ^ l ≠ 0}

lemma truncated_witness (K : Type) [Field K] (l : ℕ) :
    l + 1 ∈ smoothSizes K 0 l := by
  let f : K[X] := X^(l+1)
  let pb := AdjoinRoot.powerBasis (show f ≠ 0 from (monic_X_pow _).ne_zero)
  have hd : pb.dim = l+1 := (AdjoinRoot.powerBasis_dim _).trans (natDegree_X_pow _)
  have hf : f.eval₂ (AlgHom.id K K).toRingHom 0 = 0 := by
    simp [f]
  let p := AdjoinRoot.liftAlgHom f (AlgHom.id K K) 0 hf
  let z := AdjoinRoot.root f
  have zn : z^(l+1) = 0 := by
    unfold z
    rw [← AdjoinRoot.mk_X, ← map_pow]
    exact AdjoinRoot.mk_self
  have nz : z^l ≠ 0 := by
    unfold z
    rw [← AdjoinRoot.mk_X, ← map_pow, ne_eq, AdjoinRoot.mk_eq_zero]
    exact not_dvd_of_natDegree_lt (monic_X_pow l).ne_zero (by
      simp only [f, natDegree_X_pow, Nat.lt_succ_self])
  have nil (a : AdjoinRoot f) (ha : p a = 0) : IsNilpotent a := by
    obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective a
    have hzero : g.coeff 0 = 0 := by
      change g.eval₂ (RingHom.id K) 0 = 0 at ha
      rw [eval₂_at_zero] at ha
      exact ha
    obtain ⟨r, rfl⟩ := X_dvd_iff.mpr hzero
    refine ⟨l+1, ?_⟩
    rw [map_mul, AdjoinRoot.mk_X, mul_pow]
    exact (congrArg (fun x => x * (AdjoinRoot.mk f r)^(l+1)) zn).trans (zero_mul _)
  refine ⟨AdjoinRoot f, inferInstance, inferInstance, pb.finite, pb.finrank.trans hd, p,
    ?_, Fin.elim0, z, (fun i => i.elim0), AdjoinRoot.liftAlgHom_root _ _ _ _, ?_⟩
  · intro a
    constructor
    · intro h
      exact isUnit_iff_ne_zero.mp (h.map p)
    · intro h
      let w := algebraMap K (AdjoinRoot f) (p a)
      have hw : IsUnit w := (isUnit_iff_ne_zero.mpr h).map (algebraMap K _)
      have hr : IsNilpotent (a-w) := nil _ (by
        rw [map_sub]
        exact sub_eq_zero.mpr (p.commutes (p a)).symm)
      have h' := hr.isUnit_add_left_of_commute hw (Commute.all _ _)
      rwa [add_sub_cancel] at h'
  · simpa only [Finset.univ_eq_empty, Finset.prod_empty, one_mul] using nz

theorem smooth_upper (K : Type) [Field K] (k l : ℕ) :
    2^k * (l+1) ∈ smoothSizes K k l := by
  induction k with
  | zero => simpa using truncated_witness K l
  | succ k ih =>
    obtain ⟨A, cr, alg, fin, dim, p, hp, u, z, sq, pz, nz⟩ := ih
    let μ := inlAlgHom K A A
    let v : Fin (k+1) → TrivSqZeroExt A A :=
      Fin.cases (inr 1) (fun i => μ (u i))
    refine ⟨TrivSqZeroExt A A, inferInstance, inferInstance, ?_, ?_, p.comp (fstHom K A A),
      ?_, v, μ z, ?_, ?_, ?_⟩
    · exact inferInstanceAs (Module.Finite K (A × A))
    · change Module.finrank K (A × A) = _
      rw [Module.finrank_prod, dim, Nat.pow_succ, Nat.mul_comm (2^k) 2, Nat.mul_assoc, Nat.two_mul]
    · intro x
      rw [isUnit_iff_isUnit_fst, hp]
      rfl
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact inr_mul_inr (R := A) (1 : A) (1 : A)
      · change μ (u j) * μ (u j) = 0
        rw [← map_mul, sq, map_zero]
    · exact pz
    · rw [Fin.prod_univ_succ]
      change (inr 1 : TrivSqZeroExt A A) * (∏ i, μ (u i)) * μ z ^ l ≠ 0
      rw [mul_assoc, ← map_pow, ← map_prod, ← map_mul, mul_comm]
      change (inl _ : TrivSqZeroExt A A) * inr 1 ≠ 0
      rw [inl_mul_inr, smul_eq_mul, mul_one, ← inr_zero A]
      exact inr_injective.ne nz

theorem smooth_exact (K : Type) [Field K] (k l : ℕ) :
    IsLeast (smoothSizes K k l) (2^k * (l+1)) := by
  refine ⟨smooth_upper K k l, ?_⟩
  rintro d ⟨A, cr, alg, fin, dim, p, hp, u, z, sq, pz, nz⟩
  rw [← dim]
  have hx : (∏ i, u i) * (∏ _ : Fin l, z) ≠ 0 := by simpa using nz
  exact smooth_lower p hp u (fun _ : Fin l => z) sq (fun _ => pz) hx

/-- Allow l different nonunits instead. Repeating a common element is optimal. -/
def factorSizes (K : Type) [Field K] (k l : ℕ) : Set ℕ :=
  {d | ∃ (A : Type) (_ : CommRing A) (_ : Algebra K A),
    Module.Finite K A ∧ Module.finrank K A = d ∧
    ∃ (p : A →ₐ[K] K), (∀ a, IsUnit a ↔ p a ≠ 0) ∧
    ∃ (u : Fin k → A) (v : Fin l → A), (∀ i, u i * u i = 0) ∧ (∀ j, p (v j) = 0) ∧
      (∏ i, u i) * (∏ j, v j) ≠ 0}

theorem arbitrary_factors_exact (K : Type) [Field K] (k l : ℕ) :
    IsLeast (factorSizes K k l) (2^k * (l+1)) := by
  constructor
  · obtain ⟨A, cr, alg, fin, dim, p, hp, u, z, sq, pz, nz⟩ := smooth_upper K k l
    exact ⟨A, cr, alg, fin, dim, p, hp, u, (fun _ => z), sq, fun _ => pz, by simpa using nz⟩
  · rintro d ⟨A, cr, alg, fin, dim, p, hp, u, v, sq, pv, nz⟩
    rw [← dim]
    exact smooth_lower p hp u v sq pv nz

end
end MixedTest
