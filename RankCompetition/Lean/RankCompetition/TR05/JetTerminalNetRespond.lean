module

public import RankCompetition.TR05.JetTerminalNetMap

/-!
All orders are read using a single polynomial section and one shared real parameter.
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
variable (F : Finset I) (z : Seed A B) (W : ℝ → Bands I A B) (j : I) (U : Space A B)

def accept (N : ℕ) : Study (↥F) A B N where
  carrier := {v | ∃ b ∈ U, ∃ x y : I → Grid A B, ∀ t : ℝ, t ≠ 0 →
    send F z N v.1 + t • place j (v.2 - b) + t^2 • x + t^3 • y ∈ W t}
  zero_mem' := ⟨0,U.zero_mem,0,0,fun t _ => by simp⟩
  add_mem' := by
    rintro v w ⟨b,hb,x,y,h⟩ ⟨c,hc,x',y',g⟩
    refine ⟨b+c,U.add_mem hb hc,x+x',y+y',fun t ht => ?_⟩
    simp only [Prod.fst_add,Prod.snd_add,map_add,add_sub_add_comm (v.2) (w.2) b c,
      smul_add]
    rw [add_add_add_comm (send F z N v.1),add_add_add_comm _ _ (t^2 • x),add_add_add_comm]
    exact (W t).add_mem (h t ht) (g t ht)
  smul_mem' := by
    rintro c v ⟨b,hb,x,y,h⟩
    refine ⟨c • b,U.smul_mem c hb,c • x,c • y,fun t ht => ?_⟩
    simp only [Prod.smul_fst,Prod.smul_snd,← smul_sub,map_smul]
    rw [smul_comm t c,smul_comm (t^2) c,smul_comm (t^3) c,← smul_add,← smul_add,← smul_add]
    exact (W t).smul_mem c (h t ht)

theorem paid {v : Grid A B} (h : v∈U) :
    ((0 : Board (↥F) A N),v) ∈ accept F z W j U N :=
  ⟨v,h,0,0,fun t _ => by simp⟩

theorem oneRow (s : ↥F) {v : Aux A N} (h : carry z N v ∈ quiet W s.val) :
    (Pi.single s v,0) ∈ accept F z W j U N := by
  obtain ⟨x,y,hx⟩ := h
  refine ⟨0,U.zero_mem,x,y,fun t _ => ?_⟩
  simp only [send_one,sub_self,map_zero,smul_zero,add_zero]
  exact hx t

theorem leading (h : front (accept F z W j U N) = ⊤) (s : ↥F) (x : Aux A N) :
    carry z N x ∈ shown W s.val := by
  have hx : Pi.single s x ∈ front (accept F z W j U N) := by rw [h];trivial
  obtain ⟨⟨u,v⟩,⟨b,_,X,Y,hb⟩,he⟩ := hx
  change u = Pi.single s x at he
  have e : IsPoly (fun t : ℝ => t) := IsPoly.linear LinearMap.id
  refine ⟨_,(((PMap.const (send F z N u)).add
    (PMap.smul e (PMap.const (place j (v-b))))).add
    (PMap.smul (e.pow 2) (PMap.const X))).add
    (PMap.smul (e.pow 3) (PMap.const Y)),?_,hb⟩
  simp [he,send_one]

theorem trailing : back (accept F z W j (shown W j) N) ≤ shown W j := by
  intro v hv
  obtain ⟨b,hb,x,y,hx⟩ := hv
  apply ((shown W j).sub_mem_iff_left hb).mp
  have e : IsPoly (fun t : ℝ => t) := IsPoly.linear LinearMap.id
  refine ⟨_,((PMap.const (place j (v-b))).add (PMap.smul e (PMap.const x))).add
    (PMap.smul (e.pow 2) (PMap.const y)),by simp,fun t ht => ?_⟩
  apply ((W t).smul_mem_iff ht).mp
  have hg := hx t ht
  change send F z N 0 + t • place j (v-b) + t^2 • x + t^3 • y ∈ W t at hg
  rw [map_zero,zero_add] at hg
  rw [smul_add,smul_add,← mul_smul,← mul_smul,← pow_two,← pow_succ']
  exact hg

end Net

end Terminal

end RankCompetition.TR05.Jet
