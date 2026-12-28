module

public import StructureCompetition.PencilSelection.ChartParameters

/-!
# Every positive polar chart is represented by the forty-five coordinates

PAIR-OBSTRUCTION.md §6 and CUBIC-LINE.md §1. Give coordinates
to the actual readout offsets. The overall multiplier and input
translation remain independent real entries.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

variable {P : Prefix} {F G z : ℝ[X]}

theorem parameter_cover (h : PolarPair P F G) (hz : z ∈ P.V) (a s : ℝ) :
    ∃ x : Parameters44, parameterPrefix x = P ∧ 0 < x 23 ∧ parameterF x = F ∧
      parameterG x = G ∧ parameterW x = z ∧ x 43 = a ∧ x 44 = s := by
  obtain ⟨m,N,R,K,t,b,h,hu,hv⟩ := h
  obtain ⟨m1,m2,m3,m4,hm⟩ := slots_iff.mp h.center
  obtain ⟨r1,r2,r3,hr⟩ := h.coordinates
  obtain ⟨n1,n2,n3,n4,hn⟩ := slots_iff.mp h.split
  obtain ⟨k1,k2,k3,k4,hk⟩ := slots_iff.mp h.cross
  obtain ⟨u1,u2,u3,u4,u5,u6,he⟩ := oldSlots_exhaust hu
  obtain ⟨v1,v2,v3,v4,v5,v6,hf⟩ := oldSlots_exhaust hv
  obtain ⟨w1,w2,w3,w4,w5,w6,hg⟩ := oldSlots_exhaust hz
  let x : Parameters44 := ![P.d,P.e,P.h6,P.h5,P.h4,P.h3,P.h2,P.h1,m1,m2,m3,m4,
    r1,r2,r3,n1,n2,n3,n4,k1,k2,k3,k4,t,b,
    u1,u2,u3,u4,u5,u6,v1,v2,v3,v4,v5,v6,w1,w2,w3,w4,w5,w6,a,s]
  have ha : parameterM x = m := hm.symm
  have hb : parameterN x = N := hn.symm
  have hc : parameterR x = R := by
    change fourSlots P 1 r1 r2 r3 = R
    rw [fourSlots,map_one,one_mul,← hr]
  have hd : parameterK x = K := hk.symm
  have hp : parameterPrefix x = P := rfl
  have hx : parameterA x = polarA P m N R K t := by
    rw [parameterA,hp,ha,hb,hc,hd]
    rfl
  have hy : parameterB x = polarB P m N R K := by rw [parameterB,hp,ha,hb,hc,hd]
  have h₁ : parameterU x = F-polarA P m N R K t-C b*polarB P m N R K := he
  have h₂ : parameterV x = G-polarB P m N R K := hf
  refine ⟨x,hp,h.positive,?_,?_,hg,rfl,rfl⟩
  · rw [parameterF,hx,hy,h₁,show x 24 = b from rfl]; ring
  rw [parameterG,hy,h₂,add_sub_cancel]

theorem exact_of_separated (hs : StandardPair F G) (hm : separated P F G 0) :
    ExactMarks P F G := by
  have h (s : ℝ) (h : mark P F G s) : F+C s*G ∈ P.V*P.V :=
    MarkValue.square (show MarkValue P (F+C s*G) from h)
  have he : P.plane F G ≤ P.V*P.V := by
    obtain ⟨s,t,hn,_,hu,hv⟩ := hm
    rw [← plane_interpolate P hn]
    exact augment_le (augment_le (V_le_V_square P) (h s hu)) (h t hv)
  exact ⟨hs,he (plane_left P F G),he (plane_right P F G),hm⟩

theorem ExactMarks.usable (hm : ExactMarks P F G) (hg : PairGuards F G) :
    Usable (upper (packed F G)) (lower (packed F G)) := by
  let Q : RawPencil := ⟨P,F,G,hm.standard,hm.first,hm.second,hg,1,1,0,one_ne_zero,one_ne_zero⟩
  simpa only [Q,RawPencil.f,RawPencil.g,taylor_zero,map_one,one_mul] using Q.guarded.2

end
end StructureCompetition.PencilSelection
