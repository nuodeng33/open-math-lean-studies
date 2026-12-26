module

public import RankCompetition.TR05.TwinPlaces

/-!
Independence on a square shared by two distinct pairs, by triangular elimination.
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

omit [Fintype I] in
private theorem diff {i j : I} (hij : i ≠ j) {a b : ℝ}
    (hl : a+b = 0) (hh : s.w i * a + s.w j * b = 0) : a=0 ∧ b=0 := by
  have hx : (s.w i - s.w j) * a = 0 := by linear_combination hh - s.w j * hl
  have ha := (mul_eq_zero.mp hx).resolve_left (sub_ne_zero.mpr (s.w.injective.ne hij))
  exact ⟨ha,by linarith⟩

set_option maxHeartbeats 950000 in
theorem cross (hs : s.Silent v u) {i j : I} (hij : i ≠ j) :
    (v j).1.1 (s.a.p i) = 0 ∧ (v j).1.2 (s.a.p i) = 0 ∧
    (v j).1.1 (s.a.q i) = 0 ∧ (v j).1.2 (s.a.q i) = 0 ∧
    (v i).2.1 (s.b.p j) = 0 ∧ (v i).2.2 (s.b.p j) = 0 ∧
    (v i).2.1 (s.b.q j) = 0 ∧ (v i).2.2 (s.b.q j) = 0 := by
  have hqq (e : Bool) := hs (s.a.q i) (s.b.q j) (s.occupied (i:=i) (j:=j) (.inr rfl) (.inr rfl)) e
  have loqq := hqq false
  have hiqq := hqq true
  have fqq (e : Bool) := s.paired v u (s.a.q i) (s.b.q j) e hij (.inr rfl) (.inr rfl)
  simp [fqq,entry,radial,base,edge,first,second,node,Side.single,spike,rise,hij,Ne.symm hij] at loqq hiqq
  have hpq (e : Bool) := hs (s.a.p i) (s.b.q j) (s.occupied (i:=i) (j:=j) (.inl rfl) (.inr rfl)) e
  have lopq := hpq false
  have hipq := hpq true
  have fpq (e : Bool) := s.paired v u (s.a.p i) (s.b.q j) e hij (.inl rfl) (.inr rfl)
  simp [fpq,entry,radial,base,edge,first,second,node,Side.single,spike,rise,hij,Ne.symm hij] at lopq hipq
  have hqp (e : Bool) := hs (s.a.q i) (s.b.p j) (s.occupied (i:=i) (j:=j) (.inr rfl) (.inl rfl)) e
  have loqp := hqp false
  have hiqp := hqp true
  have fqp (e : Bool) := s.paired v u (s.a.q i) (s.b.p j) e hij (.inr rfl) (.inl rfl)
  simp [fqp,entry,radial,base,edge,first,second,node,Side.single,spike,rise,hij,Ne.symm hij] at loqp hiqp
  have hpp (e : Bool) := hs (s.a.p i) (s.b.p j) (s.occupied (i:=i) (j:=j) (.inl rfl) (.inl rfl)) e
  have lopp := hpp false
  have hipp := hpp true
  have fpp (e : Bool) := s.paired v u (s.a.p i) (s.b.p j) e hij (.inl rfl) (.inl rfl)
  simp [fpp,entry,radial,base,edge,first,second,node,Side.single,spike,rise,hij,Ne.symm hij] at lopp hipp
  obtain ⟨hyq,hxq⟩ := s.diff hij (a := (v i).2.1 (s.b.q j)) (b := (v j).1.1 (s.a.q i))
    (by linarith only [loqq]) (by linarith only [hiqq])
  rw [hyq] at hipq
  rw [hxq] at hiqp
  obtain ⟨hwq,hxp⟩ := s.diff hij (a := (v i).2.2 (s.b.q j)) (b := (v j).1.1 (s.a.p i))
    (by linarith only [lopq]) (by linarith only [hipq])
  obtain ⟨hyp,hzq⟩ := s.diff hij (a := (v i).2.1 (s.b.p j)) (b := (v j).1.2 (s.a.q i))
    (by linarith only [loqp]) (by linarith only [hiqp])
  rw [hyp,hxp] at hipp
  obtain ⟨hwp,hzp⟩ := s.diff hij (a := (v i).2.2 (s.b.p j)) (b := (v j).1.2 (s.a.p i))
    (by linarith only [lopp]) (by linarith only [hipp])
  exact ⟨hxp,hzp,hxq,hzq,hyp,hwp,hyq,hwq⟩

end Frame

end RankCompetition.TR05.Twin
