module

public import RankCompetition.TR05.JetTerminalNetReceive
public import RankCompetition.TR05.JetTerminalNetRespond

/-!
Separate the primary broadcast from its residual in each final row.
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

theorem primary_list {N : ℕ} {z : Seed A B} {U : Space A B}
    (hl : ∀ p < N, line z p ∈ U) (p : ℕ) (hp : p<N) : bandSum (mainCell z) p ∈ U := by
  have ha (m : ℕ) (hm : m < N) : bandSum (halfCell z) m ∈ U := by
    induction m with
    | zero => simpa [bandSum,halfCell,upto_zero,convolution] using hl 0 hm
    | succ m ih => rw [half_step]; exact U.add_mem (hl _ hm) (ih (by omega))
  induction p with
  | zero => simpa [bandSum,mainCell,upto_zero,convolution] using hl 0 hp
  | succ p ih => rw [main_step]; exact U.add_mem (ha _ hp) (ih (by omega))

variable {F : Finset I} {W : ℝ → Bands I A B} {j : I} {z : Seed A B}
    (U : Space A B)

theorem accept_mov {v : Board (↥F) A N × Grid A B}
    (h : ∀ t : ℝ, t ≠ 0 → send F z N v.1 + t • place j v.2 ∈ W t) :
    v ∈ accept F z W j U N := by
  refine ⟨0,U.zero_mem,0,0,fun t ht => ?_⟩
  rw [sub_zero,smul_zero,smul_zero,add_zero,add_zero]
  exact h t ht

variable {D : Net I} {x : I → Seed A B}

def Streams (D : Net I) (x : I → Seed A B) (W : ℝ → Bands I A B) : Prop :=
  ∀ i, Carries W i (D.F i) (D.f i) (D.n i) (x i)

variable (h : D.Streams x W)
include h

theorem Streams.deliver (i : I) (hl : shown W (D.f i) ≤ U)
    (hm : ∀ s ∈ D.F i, ∀ p < D.n s, ∀ v, outer v (dy (x s) p) ∈ U) :
    D.test i x ≤ accept (D.F i) (x i) W (D.f i) U (D.n i) := by
  intro v hv
  apply hv
  constructor
  · exact fun _ hp t => paid _ _ _ _ _ (hl (quiet_shown _ _ ((h _).crossX hp t)))
  · exact fun _ hp t => paid _ _ _ _ _ (hl (quiet_shown _ _ ((h _).crossY hp t)))
  · exact fun s hs p hp t => paid _ _ _ _ _ (hm s hs p hp t)
  · exact fun s p hp => paid _ _ _ _ _ (hl (constant_in W (fun t _ => (h s t).dir _ p hp)))
  · intro s p hp q
    apply oneRow
    rw [carry_outer]
    exact (h s.val).crossX hp _
  · intro s p hp
    apply oneRow
    rw [send_list _ hp]
    apply primary_list (N:=D.n i) _ p hp
    exact fun l h₁ => ⟨0,0,fun t => by
      rw [smul_zero,smul_zero,add_zero,add_zero]; exact (h i t).dir _ l h₁⟩
  · intro p q hp
    apply accept_mov
    intro t ht
    simp only [joiner,send_all,carry_stamp]
    exact (h i).pairs.cell p q.val hp t ht
  intro p q l hp he
  apply accept_mov
  intro t ht
  rw [Prod.fst_sub,Prod.snd_sub,map_sub]
  simp only [joiner,send_all,carry_stamp]
  rw [← map_sub]
  exact (h i).along p q l hp he t ht

theorem Streams.receive (hf : ∀ i, front (D.test i x) = ⊤)
    (i : I) (s : ↥(D.F i)) (p : ℕ) (hp : p<D.n i) (v : A → ℝ) :
    outer v (upto (dy (x i)) p) ∈ shown W s.val := by
  have hm := h.deliver ⊤ i le_top (fun _ _ _ _ _ => trivial)
  have h₁ := Submodule.map_mono (f:=LinearMap.fst ℝ _ _) hm
  have he := leading _ _ _ _ ⊤ (top_unique ((hf i).ge.trans h₁)) s
    (outer v (basisPoint (⟨p,hp⟩ : Fin (D.n i))))
  rw [carry_outer] at he
  exact he

theorem Streams.second [Fintype I] (H : D.Valid a b r) (hf : ∀ i, front (D.test i x) = ⊤)
    (i : I) : back (D.test i x) ≤ shown W (D.f i) := by
  refine le_trans ?_ (trailing (N:=D.n i) (D.F i) (x i) W (D.f i))
  apply Submodule.comap_mono
  apply h.deliver _ i le_rfl
  intro s hs p hp v
  let q : ↥(D.F s) := ⟨D.f i,(H.recv i s).mp hs⟩
  have h₀ := h.receive hf s q p hp v
  cases p with
  | zero => rw [upto_zero] at h₀; exact h₀
  | succ p =>
    have he := (shown W q.val).sub_mem h₀ (h.receive hf s q p (by omega) v)
    rw [show outer v (upto (dy (x s)) (p+1)) - outer v (upto (dy (x s)) p) =
        outer v (dy (x s) (p+1)) by funext c;simp [outer,upto_succ,mul_add]] at he
    exact he

end Net

end Terminal

end RankCompetition.TR05.Jet
