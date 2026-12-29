module

public import RankCompetition.TR05.JetTerminalFlexView
public import RankCompetition.TR05.JetTerminalNetDeficit
public import RankCompetition.TR05.JetTerminalNetDeliver

/-!
Include the auxiliary broadcasts temporarily. Their codimension will be charged in the final count.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

namespace Terminal
open Circuit Polynomial RankCompetition.TR05.Group
variable {I A B : Type} {N u k L a b d r : ℕ}
namespace Net
variable {D : Net I} {W : ℝ → Bands I A B} {z : I → Seed A B}

theorem Streams.masked (h : D.Streams z W) (i : I) : D.Streams (mask i z) W := by
  intro s t
  by_cases he : s=i
  · subst s;rw [mask_self];exact h i t
  rw [mask, ite_eq_right he]
  constructor
  · intro j p _
    have he' : line ((((z s).1.1,0),0) : Seed A B) p = 0 := by ext; simp [line,term]
    simp [he']
  · intro u p _
    have he' (f : I → ℝ[X]) : columnX u (0 : B → ℝ[X]) f p = 0 := by
      ext; simp [columnX]
    simp [he']
  exact (h s t).right

variable [Fintype I] {i : I}

def raised (D : Net I) (z : I → Seed A B) (W : ℝ → Bands I A B) (j : I) : Space A B :=
  (D.raiseSpace z (special W)).comap (place j)

omit [Fintype I] in
theorem shown_raised (D : Net I) (z : I → Seed A B) (W : ℝ → Bands I A B) (j : I) :
    shown W j ≤ D.raised z W j :=
  Submodule.comap_mono le_sup_left

omit [Fintype I] in
theorem raised_first (D : Net I) (z : I → Seed A B) (W : ℝ → Bands I A B)
    (i : I) (s : ↥(D.F i)) (p : ℕ) (hp : p<D.n i) (v : A → ℝ) :
    outer v (upto (dy (z i)) p) ∈ D.raised z W s.val := by
  apply Submodule.mem_sup_right
  apply le_iSup (fun l => (send (D.F l) (z l) (D.n l)).range) i
  refine ⟨Pi.single s (outer v (basisPoint (⟨p,hp⟩ : Fin (D.n i)))),?_⟩
  rw [send_one,carry_outer]

theorem raised_spread (D : Net I) (z : I → Seed A B) (W : ℝ → Bands I A B)
    (i s : I) (hs : s∈D.inputs i) (p : ℕ) (hp : p<D.n s) (v : A → ℝ) :
    outer v (dy (z s) p) ∈ D.raised z W (D.f i) := by
  let q : ↥(D.F s) := ⟨D.f i,(mem_filter.mp hs).2⟩
  have h₀ := D.raised_first z W s q p hp v
  cases p with
  | zero => rw [upto_zero] at h₀; exact h₀
  | succ p =>
    have he := (D.raised z W q.val).sub_mem h₀ (D.raised_first z W s q p (by omega) v)
    rw [show outer v (upto (dy (z s)) (p+1)) - outer v (upto (dy (z s)) p) =
        outer v (dy (z s) (p+1)) by funext c;simp [outer,upto_succ,mul_add]] at he
    exact he

variable (h : D.Streams z W)
include h

theorem Streams.compare (hi : i∉D.F i) :
    D.frame i z ≤ accept (D.F i) (z i) W (D.f i) (D.raised z W (D.f i)) (D.n i) := by
  have hl := D.shown_raised z W (D.f i)
  intro x hx
  apply hx
  constructor
  · apply (D.base i _).enlarge
    have hd := (h.masked i).deliver _ i hl (fun s hs p hp t => by
      have hn : s≠i := by rintro rfl; contradiction
      have hz : outer t (dy (mask i z s) p) = 0 := by
        ext; simp [outer,dy,mask,hn]
      rw [hz]
      exact Submodule.zero_mem _)
    rwa [mask_self] at hd
  · exact fun _ hp t => paid _ _ _ _ _ (hl (quiet_shown _ _ ((h _).crossX hp t)))
  · exact fun _ hp t => paid _ _ _ _ _ (hl (quiet_shown _ _ ((h _).crossY hp t)))
  · exact fun s hs p hp t => paid _ _ _ _ _ (D.raised_spread z W i s hs p hp t)
  · exact fun s p hp => paid _ _ _ _ _ (hl (constant_in W (fun t _ => (h s t).dir _ p hp)))

end Net

end Terminal

end RankCompetition.TR05.Jet
