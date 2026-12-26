module

public import RankCompetition.TR05.TwinPlaces

/-!
Gauge fixing leaves seven independent columns on each two-by-two square.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Twin

open RankCompetition.TR05.Group
variable {A B C D I J L : Type}

namespace Frame
variable (s : Frame A B I) [Fintype I] (v : I → Node A B) (u : I → Bool → Coeff)

set_option maxHeartbeats 850000 in
theorem diagonal (hs : s.Silent v u) (i : I) (hg : s.gauge i (v i) = 0) :
    u i = 0 ∧ (v i).1.1 (s.a.q i) = 0 ∧
    (v i).2.1 (s.b.q i) = 0 ∧ (v i).2.2 (s.b.q i) = 0 := by
  have hg' : ((v i).1.1 (s.a.p i),(v i).2.1 (s.b.p i),(v i).1.2 (s.a.p i),
      (v i).1.2 (s.a.q i),(v i).2.2 (s.b.p i)) = ((0:ℝ),0,0,0,0) := hg
  simp only [Prod.mk.injEq] at hg'
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hg'
  have hpp (e : Bool) := hs (s.a.p i) (s.b.p i) (s.occupied (i:=i) (j:=i) (.inl rfl) (.inl rfl)) e
  have lopp := hpp false
  have hipp := hpp true
  have fpp (e : Bool) := s.single v u (s.a.p i) (s.b.p i) e i (by intro l h;simp [h]) (by intro l h;simp [h])
  simp [fpp,entry,radial,base,edge,first,second,node,Side.single,spike,rise,h₁,h₂,h₃,h₅] at lopp hipp
  have hpq (e : Bool) := hs (s.a.p i) (s.b.q i) (s.occupied (i:=i) (j:=i) (.inl rfl) (.inr rfl)) e
  have lopq := hpq false
  have hipq := hpq true
  have fpq (e : Bool) := s.single v u (s.a.p i) (s.b.q i) e i (by intro l h;simp [h]) (by intro l h;simp [h])
  simp [fpq,entry,radial,base,edge,first,second,node,Side.single,spike,rise,h₁,h₃] at lopq hipq
  have hqp (e : Bool) := hs (s.a.q i) (s.b.p i) (s.occupied (i:=i) (j:=i) (.inr rfl) (.inl rfl)) e
  have loqp := hqp false
  have hiqp := hqp true
  have fqp (e : Bool) := s.single v u (s.a.q i) (s.b.p i) e i (by intro l h;simp [h]) (by intro l h;simp [h])
  simp [fqp,entry,radial,base,edge,first,second,node,Side.single,spike,rise,h₂,h₄,h₅] at loqp hiqp
  have hqq (e : Bool) := hs (s.a.q i) (s.b.q i) (s.occupied (i:=i) (j:=i) (.inr rfl) (.inr rfl)) e
  have loqq := hqq false
  have hiqq := hqq true
  have fqq (e : Bool) := s.single v u (s.a.q i) (s.b.q i) e i (by intro l h;simp [h]) (by intro l h;simp [h])
  simp [fqq,entry,radial,base,edge,first,second,node,Side.single,spike,rise,h₄] at loqq hiqq
  have hw : (v i).2.2 (s.b.q i) = 0 := by linarith only [lopq,loqp]
  simp [hw] at hipq
  have hx : (v i).1.1 (s.a.q i) = 0 := by linarith only [hipq,hiqp,loqq]
  refine ⟨?_,hx,by linarith only [hx,loqq],hw⟩
  funext e
  cases e
  · exact Prod.ext lopp loqp
  exact Prod.ext hipp (by simp [hx] at hiqp;exact hiqp)

end Frame

end RankCompetition.TR05.Twin
