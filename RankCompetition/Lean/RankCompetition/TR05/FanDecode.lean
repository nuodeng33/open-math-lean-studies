module

public import RankCompetition.TR05.FanComplete
public import RankCompetition.TR05.FanGlue
public import RankCompetition.TR05.FanSpark

/-!
Project the angular columns onto a small auxiliary coordinate set.
For each coordinate, sufficiently few labels are active to identify
all coefficients. The choice of the original radial slots is retained.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Fan

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
open RankCompetition.TR05.Confluence
variable {I J K Q L R M A B : Type}

def keep (H : Labels I) (T : Finset I) := insert H.a (insert H.b T)

structure Decode (C : Chart K Q) (H : Labels I) (e : K) (T : Finset I)
    (x : X I K) (P : (Q → ℝ) →ₗ[ℝ] (B → ℝ)) (f : I → K → B) : Prop where
  span : P.ker ≤ Vertices.zeros C P
  radial : IndependentOn C H (keep H T) x
  vanish : ∀ i ∈ keep H T, P (ray C H x i) = 0
  support : ∀ i ∈ T, ∀ z : X I K, ∀ b ∉ Set.range (f i), P (move C H x i z) b = 0
  zero : ∀ z : X I K, z H.a e = 0 →
    (∀ i ∈ T, P (move C H x i z) = 0) → ∀ i ∈ T, z i = 0

variable {C : Chart K Q} {H : Labels I} {e : K} {T : Finset I}
  {x : X I K} {P : (Q → ℝ) →ₗ[ℝ] (B → ℝ)} {f : I → K → B}

theorem moved {y : X I K} (h : ∀ i ∈ keep H T, y i = x i) (i) (hi : i ∈ T) (z : X I K) :
    move C H y i z = move C H x i z := by
  simp only [move_apply,h H.a (by simp [keep]),h H.b (by simp [keep]),h i (by simp [keep,hi])]

variable [Fintype I] [Fintype Q] [Fintype B] [Fintype L]

theorem Decode.possible (h : Decode C H e T x P f)
    (hd : Fintype.card I + Fintype.card B ≤ Fintype.card Q)
    (hc : ∀ b, (T.filter (fun i => b ∈ Set.range (f i))).card ≤ Fintype.card L) :
    Possible C H e T L := by
  obtain ⟨y,hy,hr,hz⟩ :=
    h.radial.complete (by simp [keep]) (by simp [keep]) h.vanish h.span hd
  obtain ⟨g,hg⟩ := spark L I
  let G : Coeff L I := fun j i => if i ∈ T then g j i else 0
  refine ⟨y,G,fun _ i hi => by simp [G,hi],test_iff.mpr ?_⟩
  intro z u he ho ht
  have hm (b : B) : (fun i => if i ∈ T then P (move C H x i z) b else 0) = 0 := by
    refine hg _ (hc b) _ ?_ ?_
    · intro i hi
      by_cases h₁ : i ∈ T
      · have h₂ : b ∉ Set.range (f i) := fun hw => hi (mem_filter.mpr ⟨h₁,hw⟩)
        simp [h₁,h.support i h₁ z b h₂]
      simp [h₁]
    intro j
    have hh := congrFun (congrArg P (ht j)) b
    simp only [row,map_sum,map_add,map_smul,hz,smul_zero,zero_add,Finset.sum_apply,
      Pi.smul_apply,smul_eq_mul,map_zero,Pi.zero_apply] at hh
    refine Eq.trans ?_ hh
    apply sum_congr rfl
    intro i _
    by_cases h₁ : i ∈ T
    · simp only [G,h₁,ite_true,moved hy i h₁ z]
    simp [G,h₁]
  have ha := h.zero z he (fun i hi => funext fun b => by
    simpa only [hi,ite_true,Pi.zero_apply] using congrFun (hm b) i)
  have hv : z = 0 := funext fun i => if hi : i ∈ T then ha i hi else ho i hi
  subst z
  refine ⟨rfl,?_⟩
  funext j i
  exact hr (u j) (by simpa [row] using ht j) i (mem_univ _)

end RankCompetition.TR05.Fan
