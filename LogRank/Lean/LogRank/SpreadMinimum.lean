module

public import LogRank.SpreadDecrement
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! A minimum over finite probability vectors. No limit of changing sample spaces is needed. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Spread

open Finset Real
open scoped Classical
variable {A B C D I G : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype I] [Fintype G]


theorem compact_laws (A : Type) [Fintype A] : CompactSpace (Law A) := by
  let S : Set (A → ℝ) := {q | Paths.Mass q}
  have h₁ : IsClosed S := by
    change IsClosed ({p : A → ℝ | ∀ a, 0 ≤ p a} ∩ {p | ∑ a, p a = 1})
    apply IsClosed.inter
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun a => isClosed_le continuous_const (continuous_apply a)
    exact isClosed_eq (by fun_prop) continuous_const
  have h₂ : S ⊆ Set.Icc (0 : A → ℝ) 1 := by
    intro p hp
    exact ⟨hp.1,fun a => (single_le_sum (fun i _ => hp.1 i) (mem_univ a)).trans_eq hp.2⟩
  exact isCompact_iff_compactSpace.mp (isCompact_Icc.of_isClosed_subset h₁ h₂)

theorem continuous_H (A : Type) [Fintype A] : Continuous (H (A := A)) := by
  unfold H Moment.entropy
  exact (continuous_finsetSum _ (fun i _ =>
    Real.continuous_mul_log.comp ((continuous_apply i).comp continuous_subtypeVal))).neg

variable [AddCommGroup G]

theorem continuous_plus (G : Type) [Fintype G] [AddCommGroup G] :
    Continuous (fun z : Law G × Law G => plus z.1 z.2) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  simp only [pair,draw]
  apply continuous_finsetSum
  intro j _
  split
  · exact (((continuous_apply j.1).comp continuous_subtypeVal).comp continuous_fst).mul
      (((continuous_apply j.2).comp continuous_subtypeVal).comp continuous_snd)
  exact continuous_const

theorem continuous_R (G : Type) [Fintype G] [AddCommGroup G] :
    Continuous (fun z : Law G × Law G => R z.1 z.2) := by
  have h := continuous_H G
  exact ((continuous_const.mul (h.comp (continuous_plus G))).sub
    (h.comp continuous_fst)).sub (h.comp continuous_snd)

def potential (p : Law G) (z : Law G × Law G) :=
  512 * R z.1 z.2 + R z.1 p + R z.2 p

theorem compact_min {T : Type} [TopologicalSpace T] [CompactSpace T] (x : T)
    (f : T × T → ℝ) (hf : Continuous f) :
    ∃ u v : T, ∀ a b, f (u,v) ≤ f (a,b) := by
  have hn : (Set.univ : Set (T × T)).Nonempty := ⟨(x,x),Set.mem_univ _⟩
  obtain ⟨z,_,hz⟩ := isCompact_univ.exists_isMinOn hn hf.continuousOn
  exact ⟨z.1,z.2,fun a b => hz (Set.mem_univ (a,b))⟩

theorem penalty_min {T : Type} [TopologicalSpace T] [CompactSpace T] (x : T)
    (f : T → T → ℝ) (hf : Continuous fun z : T × T => f z.1 z.2) :
    ∃ u v : T, ∀ a b, 512 * f u v + f u x + f v x ≤ 512 * f a b + f a x + f b x := by
  have hx : Continuous (fun i : T => f i x) :=
    hf.comp (show Continuous (fun i : T => (i,x)) from continuous_id.prodMk continuous_const)
  exact compact_min x (fun z => 512 * f z.1 z.2 + f z.1 x + f z.2 x)
    ((((continuous_const (y := (512:ℝ))).mul hf).add (hx.comp continuous_fst)).add
      (hx.comp continuous_snd))

theorem minimum (p : Law G) :
    ∃ x y : Law G, ∀ u v : Law G, potential p (x,y) ≤ potential p (u,v) := by
  let _ := compact_laws G
  exact penalty_min p R (continuous_R G)

end LogRank.Spread
