import RankCompetition.TR05.ActualTangents
import RankCompetition.TR05.MixedStart
import RankCompetition.TR05.Smoothing
import RankCompetition.TR05.SlotSite
import RankCompetition.TR05.RowPacket
import RankCompetition.TR05.Grouped

/-!
From a coupled family of mixed tangent spaces to the required
single collision of real Segre summands.
-/

set_option autoImplicit false
noncomputable section

open NLA.Statements.TR06 NLA.TR06.Segre Finset
open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
namespace RankCompetition.TR05.Pair.Block

variable {d r : ℕ} {n : Fin d → ℕ} {p : Entry n}

open RankCompetition.TR05.Confluence

theorem slot_test {P Y : Type} [Fintype P] [Fintype Y] [DecidableEq P]
    (e : P ⊕ P ⊕ Y ≃ Fin r) (i : P) (z : Nodes P Y (Coord p univ))
    (h : Confluence.Good (chart p univ) {i} z) :
    ∃ (a b : Fin r) (x : Space p r), a ≠ b ∧ x (time p a) = 0 ∧ Test a b x := by
  let a := left e i
  let b := right e i
  have hab : a ≠ b := apart e i
  let y := assign e z i
  let m (j : Fin r) : ℝ := if j ∈ Pair.ordinary a b then 1 else 0
  let x := pack univ p y 0 m
  refine ⟨a,b,x,hab,?_,?_⟩
  · change m a = 0
    simp [m,Pair.ordinary]
  intro v ht hv
  have hh := zero_packet hab x v
    (by simp [x,m,Pair.ordinary]) (by intro j hj; simp [x,m,hj]) hv
  rw [show read univ x = y from read_pack ..] at hh
  have hu := forced e (chart p univ) z i h (v:=read univ v) (t:=amps v) ht hh
  exact univoque ht ⟨(hu a).2,(hu b).2,(hu b).1⟩ (fun j _ => hu j)

theorem confluent_test (p : Entry n) (hd : 3 ≤ d) (hn : ∀ i, 2 ≤ n i)
    (hr : 2 ≤ r) (hg : GenericComplexIdentifiable n r)
    (hs : ((r+1)/2-1 + Growth.Height p univ)*(2*Growth.Height p univ+1) <
      Fintype.card (Cell n univ)) :
    ∃ (a b : Fin r) (x : Space p r), a ≠ b ∧ x (time p a) = 0 ∧ Test a b x := by
  let P := Fin (r/2)
  let Y := Fin (r%2)
  let e : P ⊕ P ⊕ Y ≃ Fin r :=
    Fintype.equivFinOfCardEq (by simp only [P,Y,Fintype.card_sum,Fintype.card_fin]; omega)
  let f : P ⊕ Y ≃ Fin ((r+1)/2) :=
    Fintype.equivFinOfCardEq (by simp only [P,Y,Fintype.card_sum,Fintype.card_fin]; omega)
  have hp : (univ : Finset P).Nonempty := ⟨⟨0,by omega⟩,mem_univ _⟩
  obtain ⟨y,hy⟩ := Mixed.all_mixed p f hn (S:=univ) (by simpa using hd) hs
  obtain ⟨x,hx⟩ := unrestricted_tangents p (by omega) (fun i => lt_of_lt_of_le
    (by decide : 0 < 2) (hn i)) hr hg
  obtain ⟨i,_,z,hz⟩ := one_pair (chart p univ) hp
    (ordinary_injective e (chart p univ) x hx) hy
  exact slot_test e i z hz

end RankCompetition.TR05.Pair.Block
