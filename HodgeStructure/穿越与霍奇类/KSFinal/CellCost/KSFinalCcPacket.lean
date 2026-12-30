import KSFinalCcPad

namespace KSFinal
noncomputable section
namespace CellCost
open Dyadic.Fermat Dyadic.Fermat.Letter

variable {a : ℕ}

abbrev Counts (a : ℕ) := Key a → ℕ

def output (p q : Counts a) : Word :=
  ∑ i, (p i • gate i false + q i • gate i true)

theorem output_zero (a : ℕ) : output (0:Counts a) 0=0 := by simp [output]

theorem output_add (p q u v : Counts a) :
    output (p+u) (q+v)=output p q+output u v := by
  rw [output,output,output,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.add_apply,add_smul]
  ac_rfl

theorem output_one (i : Key a) :
    output (delta i) 0=gate i false ∧ output 0 (delta i)=gate i true := by
  simp [output,delta,ite_smul]

theorem output_flux (p q : Counts a) (k : Key a) :
    flux k (output p q)=(p k:ℤ)-(q k:ℤ) := by
  rw [output,map_sum,Finset.sum_eq_single k]
  · simp [map_nsmul,gate_flux,delta,multiplier,sub_eq_add_neg]
  · intro i _ h
    simp [map_nsmul,gate_flux,delta,h]
  intro h
  exact (h (Finset.mem_univ k)).elim

theorem opposite_gates (i : Key a) : Pad a (gate i false+gate i true) := by
  let e := i.1.val
  let j := i.2.val
  have he : e<a := i.1.isLt
  have hj : j<2^e := i.2.isLt
  have h1 : live a (node false (e+1) j) := ⟨he,by rw [pow_succ];omega⟩
  have h2 : live a (node false (e+1) (j+2^e)) := ⟨he,by rw [pow_succ];omega⟩
  have h3 : live a (node false e j) := ⟨he.le,hj⟩
  have h4 : live a half := trivial
  have hh := Pad.add (Pad.add (Pad.duo h1) (Pad.duo h2)) (Pad.add (Pad.duo h3) (Pad.duo h4))
  convert hh using 1
  simp only [gate,cell,split,pair,opposite,Bool.not_false,Bool.not_true,e,j]
  ac_rfl

theorem output_pad (p : Counts a) : Pad a (output p p) := by
  apply Pad.total
  intro i
  rw [← smul_add]
  exact (opposite_gates i).scale _

end CellCost
end
end KSFinal
