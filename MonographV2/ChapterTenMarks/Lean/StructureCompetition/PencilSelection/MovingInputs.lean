module

public import StructureCompetition.PencilSelection.GaugeRows

/-!
# All possible factors in the moving old space

ONE-DIRECTION-SHARED.md §2. Use five directions and the freely
readable constant. No normalization or boundedness is required of
either input or any of its coefficients.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def movingInput (D : Data) (P : Prefix) (r a b c d : ℝ) : ℝ[X] :=
  C r*D.t+C a*D.h+C b*D.fourth P+C c*D.axis+C d*X

variable {P : Prefix} {D : Data} {l : Observers} {f : ℝ[X]}

theorem movingInput_exists (P : Prefix) (hf : f ∈ D.v) :
    ∃ r a b c d e : ℝ, f = movingInput D P r a b c d+C e := by
  obtain ⟨r,a,b,c,d,e,rfl⟩ := combo_exists hf
  refine ⟨r,a,b,c-b*P.d,d-b*P.e-(c-b*P.d)*(D.τ/2),e,?_⟩
  simp only [combo,movingInput,Data.axis,Data.fourth,map_sub,map_mul]
  ring

theorem movingInput_mem (D : Data) (P : Prefix) (r a b c d : ℝ) :
    movingInput D P r a b c d ∈ D.v :=
  D.v.add_mem (D.v.add_mem (D.v.add_mem (D.v.add_mem (mul_C_mem r (D_T D))
    (mul_C_mem a (u_v D (D_H D)))) (mul_C_mem b (e_v D (D.fourth_mem P))))
      (mul_C_mem c (e_v D D.axis_mem))) (mul_C_mem d (e_v D (D_X D)))

theorem movingInput_product (D : Data) (P : Prefix) (r s a b c d e f g h : ℝ) :
    movingInput D P r a b c d * movingInput D P s e f g h =
      C (r*s)*(D.t*D.t)+C (r*e+s*a)*(D.t*D.h)+
      C (r*f+s*b)*(D.t*D.fourth P)+C (r*g+s*c)*(D.t*D.axis)+C (r*h+s*d)*(D.t*X)+
      C (a*e)*(D.h*D.h)+C (a*f+e*b)*(D.h*D.fourth P)+
      C (a*g+e*c)*(D.h*D.axis)+C (a*h+e*d)*(D.h*X)+
      C (b*f)*(D.fourth P*D.fourth P)+C (b*g+f*c)*(D.fourth P*D.axis)+
      C (b*h+f*d)*(D.fourth P*X)+C (c*g)*(D.axis*D.axis)+
      C (c*h+g*d)*(D.axis*X)+C (d*h)*X^2 := by
  simp only [movingInput,map_add,map_mul]
  ring

def readChannel (i : Channel) (p : FullTrace ℝ) :=
  p.m*light i .rm+p.a*light i .ra+p.b*light i .rb+p.c*light i .rc+p.d*light i .rd+
    p.p*light i .rp+p.i*light i .ri+p.j*light i .rj+
    p.x*light i .rx+p.y*light i .ry+p.z*light i .rz

theorem observe_eq {p : FullTrace ℝ} (he : ∀ i, l i f = readChannel i p) : observe l f = p := by
  simp [observe,he,readChannel,light]

theorem Scans.axis_X (h : Scans P D l) (i : Channel) : l i (D.axis*X) = light i .rz := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hz⟩ := h.cols i
  have he : D.axis*X = X^3+C (D.τ/2)*X^2 := by unfold Data.axis;ring
  rw [he,map_add,hz,h.old i (e_v D (mul_C_mem _ (D_S D))),add_zero]

end
end StructureCompetition.PencilSelection
