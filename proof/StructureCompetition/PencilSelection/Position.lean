module

public import StructureCompetition.PencilSelection.AllDirections

/-!
# Recovering the two positions from actual products

PENCIL-SELECTION.md §3. Two monic products at distinct positions
are independent at the two head rows alone. If the slot coincides
with the prescribed coordinate, the entire combination is that
product modulo the prefix. No low error formula is assumed here.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def position (F p : ℝ[X]) := p.coeff 20-F.coeff 20

def Genuine (P : Prefix) (p : ℝ[X]) : Prop :=
  ∃ f ∈ P.V, ∃ g ∈ P.V, monicTwelve f ∧ monicTwelve g ∧ f*g = p

def atPositions (P : Prefix) (F G : ℝ[X]) (x s t : ℝ) : Prop :=
  s ≠ t ∧ ∃ p q, Genuine P p ∧ Genuine P q ∧ position F p = s ∧ position F q = t ∧
    F+C x*G ∈ P.plane p q

variable {P : Prefix} {F G p q v : ℝ[X]} {s t x : ℝ}

theorem Genuine.head (h : Genuine P p) : p.coeff 24 = 1 := by
  obtain ⟨f,_,g,_,hf,hg,rfl⟩ := h
  have hd : (f*g).natDegree = 24 := by rw [hf.1.natDegree_mul hg.1,hf.2,hg.2]
  rw [← hd,(hf.1.mul hg.1).coeff_natDegree]

lemma prefix_vanish (h : v ∈ P.V) {j : ℕ} (hj : 12 < j) : v.coeff j = 0 :=
  coeff_eq_zero_of_natDegree_lt ((bounded_V P v h).trans_lt hj)

theorem plane_heads (hp : Genuine P p) (hq : Genuine P q)
    (hne : position F p ≠ position F q) (h : v ∈ P.plane p q)
    (ht : v.coeff 24 = 0) (hu : v.coeff 20 = 0) : v ∈ P.V := by
  obtain ⟨a,b,r,hr,rfl⟩ := (mem_plane P).mp h
  rw [coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,prefix_vanish hr (by decide),hp.head,
    hq.head,zero_add,mul_one,mul_one] at ht
  rw [coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,prefix_vanish hr (by decide),zero_add] at hu
  have hd : p.coeff 20-q.coeff 20 ≠ 0 :=
    sub_ne_zero.mpr (fun h => hne (by rw [position,position,h]))
  have hz : a*(p.coeff 20-q.coeff 20) = 0 := by linear_combination hu - q.coeff 20 * ht
  have ha := (mul_eq_zero.mp hz).resolve_right hd
  rw [ha,zero_add] at ht
  simpa only [ha,ht,map_zero,zero_mul,add_zero] using hr

theorem atPositions.flip (h : atPositions P F G x s t) : atPositions P F G x t s := by
  obtain ⟨hn,p,q,hp,hq,h₁,h₂,hm⟩ := h
  refine ⟨hn.symm,q,p,hq,hp,h₂,h₁,?_⟩
  exact plane_le P (V_le_plane P q p) (plane_right P q p) (plane_left P q p) hm

theorem atPositions.hits (hf : F.Monic) (hd : F.natDegree = 24)
    (hg : G.Monic) (he : G.natDegree = 20) (h : atPositions P F G x x t) :
    mark P F G x := by
  obtain ⟨hn,p,q,hp,hq,h₁,h₂,hm⟩ := h
  have hz : F+C x*G-p ∈ P.V := by
    apply plane_heads hp hq (F := F) (by rwa [h₁,h₂])
      ((P.plane p q).sub_mem hm (plane_left P p q))
    · rw [coeff_sub,coeff_add,coeff_C_mul,hp.head,
        coeff_eq_zero_of_natDegree_lt (he.trans_lt (by decide : 20 < 24)),
        ← hd,hf.coeff_natDegree,mul_zero,add_zero,sub_self]
    rw [coeff_sub,coeff_add,coeff_C_mul,← he,hg.coeff_natDegree,mul_one]
    rw [he]
    unfold position at h₁
    linarith
  obtain ⟨f,hf,g,hg,ha,hb,rfl⟩ := hp
  exact ⟨f,hf,g,hg,ha,hb,hz⟩

theorem marked_position (hg : G.Monic) (he : G.natDegree = 20)
    {d e : ℝ[X]} (hd : d ∈ P.D) (hl : e ∈ P.D)
    (hm : mark P (F+d) (G+e) t) :
    ∃ p, Genuine P p ∧ position F p = t ∧ F+d+C t*(G+e)-p ∈ P.V := by
  obtain ⟨f,hf,g,hg',ha,hb,hv⟩ := hm
  refine ⟨_,⟨f,hf,g,hg',ha,hb,rfl⟩,?_,hv⟩
  have hx := prefix_vanish hv (by decide : 12 < 20)
  rw [coeff_sub,coeff_add,coeff_C_mul,high_preserved P hd _ (by decide),
    high_preserved P hl _ (by decide),← he,hg.coeff_natDegree,mul_one,he] at hx
  unfold position
  linarith

end
end StructureCompetition.PencilSelection
