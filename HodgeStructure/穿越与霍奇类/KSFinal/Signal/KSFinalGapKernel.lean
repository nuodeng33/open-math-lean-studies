import KSFinalGapAlt

namespace KSFinal
noncomputable section
namespace Gap
open Forms


open KSFull KSFinal.Actual KSFinal.Quartic KSFinal.Budget
variable {d : ℚ} (hd : d≠0) (B : TraceFrame (system hd).Z (tr ℚ KSFull.C) 4)
local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)

open Criterion

theorem conjugation (i : Axis) :
    (system hd).τ i = (weight d i)⁻¹ •
      Criterion.sandwich ((system hd).E i) ((system hd).E i) := by
  apply LinearMap.ext
  intro x
  let E := (system hd).E i
  change E*(x*((weight d i)⁻¹ • E))=(weight d i)⁻¹ • (E*x*E)
  rw [mul_smul_comm,mul_smul_comm,mul_assoc]

theorem kernel_slot (i : Axis) (M : Actual.O) (a : Address) :
    tensorMap (kernel χ (move hd i M)) a =
      ((weight d i)⁻¹ • slot 2 (axes d i) (slot 3 (axes d i) (tensorMap (kernel χ M)))) a := by
  change kernel χ (M*(system hd).τ i) (a 0) (a 1) (a 2) (a 3)=_
  rw [conjugation,mul_smul_comm,map_smul]
  simp only [Pi.smul_apply,smul_eq_mul,slot_val,Function.update_of_ne (by decide : (3:Fin 4)≠2),
    Layer.pre_sand χ skew,Signal.system_adj hd]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [mul_assoc]
  have ht : tensorMap (kernel χ M) (Function.update (Function.update a 2 k) 3 l) =
      kernel χ M (a 0) (a 1) k l := by
    change Signal.array₄ (kernel χ M) _=_
    simp only [Signal.array₄,Function.update_self,Function.update_of_ne (by decide : (0:Fin 4) ≠ 2),
      Function.update_of_ne (by decide : (0:Fin 4) ≠ 3),
      Function.update_of_ne (by decide : (1:Fin 4) ≠ 2),
      Function.update_of_ne (by decide : (1:Fin 4) ≠ 3),
      Function.update_of_ne (by decide : (2:Fin 4) ≠ 3)]
  rw [ht]
  rfl

def form (G : Energy ℚ Arr) := pull (packetEnergy G) (kernel χ) (Layer.ker_inj χ)

theorem form_val (G : Energy ℚ Arr) (M N : Actual.O) :
    (form G).B M N=(packetEnergy G).B (kernel χ M) (kernel χ N) := rfl

theorem form_alt (G : Energy ℚ Arr) (M N : Actual.O) (hp : Alt (kernel χ M)) :
    (form G).B M N=(packetEnergy G).B (kernel χ M) (unpack χ N) :=
  (normalize G (kernel χ M) hp (kernel χ N)).symm

theorem form_invariant (G : Energy ℚ Arr) (h : adapted d G) (i : Axis) (M N : Actual.O) :
    (form G).B (move hd i M) (move hd i N) = (form G).B M N := by
  have hk (X : Actual.O) := funext (kernel_slot hd i X)
  have ht := symmetric_adapted G h
  rw [form_val,form_val,packet_val,packet_val,hk,hk,map_smul,map_smul,LinearMap.smul_apply,
    smul_eq_mul,smul_eq_mul,ht,ht]
  have he : |weight d i| * |weight d i|=weight d i*weight d i := by
    rw [← sq,← sq,sq_abs]
  rw [← mul_assoc |weight d i|,he]
  field_simp [weight_ne hd]

end Gap
end
end KSFinal
