import KSFinalGapRight

namespace KSFinal
noncomputable section
namespace Gap
open Forms


open KSFull KSFinal.Actual KSFinal.Quartic KSFinal.Budget
variable {d : ℚ} (hd : d≠0) (B : TraceFrame (system hd).Z (tr ℚ KSFull.C) 4)
local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)

abbrev Arr := ArrayT ℚ 4
abbrev Address := Fin 4 → KSFull.C

def start : Energy ℚ Arr where
  B := LinearMap.mk₂ ℚ (fun x y : Arr => ∑ i, x i*y i)
    (fun _ _ _ => by simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib])
    (fun _ _ _ => by simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum])
    (fun _ _ _ => by simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib])
    (fun _ _ _ => by
      simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _)
  symm x y := by
    change (∑ i, x i*y i)=∑ i, y i*x i
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  pos x h := by
    obtain ⟨i,hi⟩ := not_forall.mp (mt funext h)
    exact Finset.sum_pos' (fun t _ => mul_self_nonneg (x t))
      ⟨i,Finset.mem_univ _,mul_self_pos.mpr hi⟩

def slot (a : Fin 4) (G : QMat) : Module.End ℚ Arr where
  toFun p := inSlot a G p
  map_add' p q := by
    funext i
    simp only [inSlot,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' c p := by
    funext i
    simp only [inSlot,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,RingHom.id_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem slot_val (a : Fin 4) (G : QMat) (p : Arr) (i : Address) :
    slot a G p i=∑ r, G (i a) r*p (Function.update i a r) := rfl

theorem slot_one (a : Fin 4) (p : Arr) : slot a 1 p=p := by
  funext i
  rw [slot_val,Finset.sum_eq_single_of_mem (i a) (Finset.mem_univ _) (by
    intro t _ ht
    rw [Matrix.one_apply_ne ht.symm,zero_mul]),Matrix.one_apply_eq,one_mul,Function.update_eq_self]

theorem slot_square (a : Fin 4) (i : Axis) (p : Arr) :
    slot a (axes d i) (slot a (axes d i) p)=weight d i • p := by
  change inSlot a _ (inSlot a _ p) = _
  rw [slot_same,axis_square,slot_scale]
  exact congrArg (weight d i • ·) (slot_one a p)

theorem slot_pair (a b : Fin 4) (i k : Axis) :
    (∀ p, slot a (axes d i) (slot b (axes d k) p) = slot b (axes d k) (slot a (axes d i) p)) ∨
    (∀ p, slot a (axes d i) (slot b (axes d k) p) = -slot b (axes d k) (slot a (axes d i) p)) := by
  by_cases h : a=b
  · subst b
    by_cases h : i=k
    · subst k;exact Or.inl fun _ => rfl
    right
    intro p
    change inSlot a _ (inSlot a _ p) = -inSlot a _ (inSlot a _ p)
    rw [slot_same,slot_same,Actual.anti d i k h]
    funext u
    simp only [inSlot,Matrix.neg_apply,neg_mul,Finset.sum_neg_distrib,Pi.neg_apply]
  exact Or.inl fun p => slot_other a b h _ _ p

def adapted (d : ℚ) (G : Energy ℚ Arr) :=
  ∀ (a : Fin 4) (i : Axis), G.similar (slot a (axes d i)) |weight d i|

include hd in
theorem adapted_exists : ∃ G : Energy ℚ Arr, adapted d G := by
  obtain ⟨G,hG⟩ := Energy.simultaneous
    (fun p : Fin 4 × Axis => slot p.1 (axes d p.2)) (fun p => weight d p.2)
    (fun p => weight_ne hd p.2) (fun p => slot_square p.1 p.2)
    (fun p q => slot_pair _ _ _ _) start
  exact ⟨G,fun a i => hG (a,i)⟩

end Gap
end
end KSFinal
