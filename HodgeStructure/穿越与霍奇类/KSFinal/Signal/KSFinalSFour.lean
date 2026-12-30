import KSFinalSThreshold

namespace KSFinal
noncomputable section
namespace Signal
open Forms


open KSFull KSFinal.Actual KSFinal.Quartic KSFinal.Budget
variable {d : ℚ}
local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)


variable {I : Type} {K : I → IntermediateField ℚ ℝ}

def array₄ {k : Type} [Field k] (p : Forms.Fourth k KSFull.C) : ArrayT k 4 :=
  fun i => p (i 0) (i 1) (i 2) (i 3)

def act₄ {k : Type} [Field k] (G : KSFull.M k) (p : Forms.Fourth k KSFull.C)
    (i j k l : KSFull.C) :=
    (∑ t, G i t * p t j k l) + (∑ t, G j t * p i t k l) +
    ((∑ t, G k t * p i j t l) + (∑ t, G l t * p i j k t))

theorem four_entries {k : Type} [Field k] (G : KSFull.M k) (p : Forms.Fourth k KSFull.C)
    (i : Fin 4 → KSFull.C) :
    action G (array₄ p) i=act₄ G p (i 0) (i 1) (i 2) (i 3) := by
  rw [action,Fin.sum_univ_four]
  simp only [inSlot,Pi.add_apply,array₄,act₄,Function.update_self,
    Function.update_of_ne (by decide : (0:Fin 4)≠1),
    Function.update_of_ne (by decide : (0:Fin 4)≠2),
    Function.update_of_ne (by decide : (0:Fin 4)≠3),
    Function.update_of_ne (by decide : (1:Fin 4)≠0),
    Function.update_of_ne (by decide : (1:Fin 4)≠2),
    Function.update_of_ne (by decide : (1:Fin 4)≠3),
    Function.update_of_ne (by decide : (2:Fin 4)≠0),
    Function.update_of_ne (by decide : (2:Fin 4)≠1),
    Function.update_of_ne (by decide : (2:Fin 4)≠3),
    Function.update_of_ne (by decide : (3:Fin 4)≠0),
    Function.update_of_ne (by decide : (3:Fin 4)≠1),
    Function.update_of_ne (by decide : (3:Fin 4)≠2),add_assoc]

theorem rational_tensor (F : FamilyData K d) (p : Packet) (hp : Layer.passes F p) :
    ∀ i, action (periodV ℝ d (F.x i) (F.y i)) (liftArray (array₄ p))=0 := by
  intro i
  let G := periodV ℝ d (F.x i) (F.y i)
  let q := fun a b c e => (p a b c e : ℝ)
  change action G (array₄ q)=0
  funext t
  rw [four_entries]
  exact (Layer.inv_iff G p).mp (hp.2 i) (t 0) (t 1) (t 2) (t 3)

theorem every_pair (F : FamilyData K d) (hd : 0<d) (h : F.all)
    (p : Packet) (hp : Layer.passes F p) (i j : Fin 8) (hij : i≠j) :
    action (eV d i*eV d j) (array₄ p)=0 := by
  let z := canonical hd
  obtain ⟨hx,hy,he⟩ := frame_norm z
  have hh := (h _ _).mp (rational_tensor F p hp) _ _ hx hy he
  rw [frame_expand] at hh
  obtain ⟨a,b,c,e⟩ := quit_rational (array₄ p) _ _ _ _ hh
  exact lie_generation hd z _ (stabilizer_closed (array₄ p)) ⟨a,b,c,e⟩ i j hij

theorem every_pair_axes (F : FamilyData K d) (hd : 0<d) (h : F.all)
    (p : Packet) (hp : Layer.passes F p)
    (i : Axis) (hi : i≠0) (j : Axis) (hj : j≠0) (hij : i≠j) :
    action (((system hd.ne').E i*(system hd.ne').E j).transpose) (array₄ p)=0 := by
  revert hi hj hij
  refine Fin.cases ?_ (fun u => ?_) i
  · intro hi;exact (hi rfl).elim
  refine Fin.cases ?_ (fun v => ?_) j
  · intro _ hj;exact (hj rfl).elim
  intro _ _ hu
  change action (((axes d u.succ).transpose*(axes d v.succ).transpose).transpose)
    (array₄ p)=0
  rw [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_transpose,
    axes,Fin.cons_succ,Fin.cons_succ]
  exact every_pair F hd h p hp v u (fun he => hu (congrArg Fin.succ he.symm))

end Signal
end
end KSFinal
