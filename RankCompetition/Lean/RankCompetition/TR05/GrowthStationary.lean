module

public import RankCompetition.TR05.GrowthBlocks

/-!
Stationarity for polynomial families of subspaces. The argument is
the replacement argument of Blomenhofer and Casarotti, arXiv:2312.12335,
Lemma 3.2. The fixed subspace is arbitrary. The only transitivity
input is the vanishing of common vectors in generic spans.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset StructureCompetition.RealProjection
open scoped Classical
namespace RankCompetition.TR05.Group


namespace Growth

variable {X D V : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup D] [Module ℝ D] [AddCommGroup V] [Module ℝ V]
    {n : ℕ}

def NoCommon (T : X → D →ₗ[ℝ] V) (n : ℕ) :=
  ∀ v, General (fun x : Fin n → X => v ∈ (assemble T x).range) → v = 0

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ X]
    {T : X → D →ₗ[ℝ] V}

def Meets (C : Submodule ℝ V) (T : X → D →ₗ[ℝ] V) (n a : ℕ) :=
  General (fun x : Fin n → X => finrank ℝ ↥(C ⊓ (assemble T x).range) = a)

theorem flat (C : Submodule ℝ V) (hc : NoCommon T n)
    {a b : ℕ} (ha : Meets C T n a) (hb : Meets C T (n+1) b)
    (hle : b ≤ a) : a = 0 := by
  let I (x : Fin n → X) := C ⊓ (assemble T x).range
  have move (s : Finset (Fin n)) (i : Fin n) (hi : i ∉ s) :
      General (fun z : (Fin n → X) × (Fin n → X) =>
        I (blend s z) = I (blend (insert i s) z)) := by
    have h₁ := General.lift ha (PMap.linear (blend s)) (blend_onto _)
    have h₂ := General.lift ha (PMap.linear (blend (insert i s))) (blend_onto _)
    have h₃ := General.lift hb (PMap.linear (enlarged s i)) (enlarged_onto hi)
    refine ((h₁.and h₂).and h₃).mono ?_
    rintro z ⟨⟨h₁,h₂⟩,h₃⟩
    obtain ⟨e,f⟩ := exchange T s i z
    exact (Submodule.eq_of_le_of_finrank_le (inf_le_inf_left C e)
      (h₃.le.trans (hle.trans h₁.ge))).trans
        (Submodule.eq_of_le_of_finrank_le (inf_le_inf_left C f)
          (h₃.le.trans (hle.trans h₂.ge))).symm
  have chain (s : Finset (Fin n)) :
      General (fun z : (Fin n → X) × (Fin n → X) => I z.1 = I (blend s z)) := by
    induction s using Finset.induction with
    | empty =>
      refine ⟨_,IsPoly.const 1,⟨0,one_ne_zero⟩,fun z _ => ?_⟩
      exact congrArg I (by ext; simp [blend])
    | @insert i s hi ih =>
      exact (ih.and (move s i hi)).mono fun _ h => h.1.trans h.2
  have hz := (General.lift ha (PMap.fst (F:=Fin n → X)) Prod.fst_surjective).and
    (chain univ)
  obtain ⟨x,hx⟩ := hz.left
  obtain ⟨y,hy,_⟩ := hx.some
  have hm : I x = ⊥ := by
    apply eq_bot_iff.mpr
    intro v hv
    change v = 0
    apply hc
    refine hx.mono ?_
    rintro w ⟨_,hw⟩
    have he : I x = I w := hw.trans (congrArg I (by ext; simp [blend]))
    rw [he] at hv
    exact hv.2
  change finrank ℝ ↥(I x) = a at hy
  rw [hm] at hy
  simpa using hy.symm

theorem avoid (C : Submodule ℝ V) (hp : ∀ u, PMap (fun x => T x u))
    {j : ℕ} (hc : ∀ k < n, NoCommon T k) (hs : j + finrank ℝ C ≤ n) :
    General (fun x : Fin j → X => C ⊓ (assemble T x).range = ⊥) := by
  have good (k : ℕ) : ∃ b, Meets C T k b :=
    inf_const (X:=Fin k → X) (assemble T) (poly_assemble hp) C
  obtain ⟨a,ha⟩ := good j
  by_cases he : a = 0
  · subst a
    apply General.mono ha
    intro x hx
    exact Submodule.finrank_eq_zero.mp hx
  have step (k : ℕ) (hk : j ≤ k) (hn : k ≤ n) :
      ∃ b, Meets C T k b ∧ a + k ≤ b + j := by
    induction k, hk using Nat.le_induction with
    | base => exact ⟨a,ha,le_rfl⟩
    | succ k hk ih =>
      obtain ⟨c,hu,hl⟩ := ih (by omega)
      obtain ⟨b,hb⟩ := good (k+1)
      have hlt : c < b := by
        by_contra! he'
        have := flat C (hc k hn) hu hb he'
        omega
      exact ⟨b,hb,by omega⟩
  obtain ⟨b,hb,hk⟩ := step n (by omega) le_rfl
  obtain ⟨x,hx⟩ := General.some hb
  have hlt : b ≤ finrank ℝ C := hx.ge.trans (Submodule.finrank_mono inf_le_left)
  omega

end Growth
end RankCompetition.TR05.Group
