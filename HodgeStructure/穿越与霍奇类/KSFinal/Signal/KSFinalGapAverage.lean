import KSFinalGapArray

namespace KSFinal
noncomputable section
namespace Gap
open Forms


open KSFull KSFinal.Actual KSFinal.Quartic KSFinal.Budget
variable {d : ℚ} (hd : d≠0) (B : TraceFrame (system hd).Z (tr ℚ KSFull.C) 4)
local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)

abbrev Perms := Equiv.Perm (Fin 4)

def perm (σ : Perms) : Module.End ℚ Arr where
  toFun p i := p (i ∘ σ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem perm_mul (σ τ : Perms) (p : Arr) : perm σ (perm τ p)=perm (σ*τ) p := rfl

theorem perm_one (p : Arr) : perm 1 p=p := rfl

theorem perm_slot (σ : Perms) (a : Fin 4) (G : QMat) (p : Arr) :
    perm σ (slot a G p)=slot (σ a) G (perm σ p) := by
  funext i
  change slot a G p (i ∘ σ)=_
  rw [slot_val,slot_val]
  apply Finset.sum_congr rfl
  intro k _
  have ht : Function.update (i ∘ σ) a k=(Function.update i (σ a) k) ∘ σ := by
    funext b
    by_cases h : b=a
    · subst b;simp
    simp [h,σ.injective.ne h]
  rw [ht]
  rfl

def symmetric (G : Energy ℚ Arr) : Energy ℚ Arr where
  B := LinearMap.mk₂ ℚ (fun x y => ∑ σ : Perms, G.B (perm σ x) (perm σ y))
    (fun _ _ _ => by simp only [map_add,LinearMap.add_apply,Finset.sum_add_distrib])
    (fun _ _ _ => by simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,Finset.mul_sum])
    (fun _ _ _ => by simp only [map_add,Finset.sum_add_distrib])
    (fun _ _ _ => by simp only [map_smul,smul_eq_mul,Finset.mul_sum])
  symm x y := by
    change (∑ σ : Perms, G.B (perm σ x) (perm σ y))=∑ σ : Perms, G.B (perm σ y) (perm σ x)
    exact Finset.sum_congr rfl fun _ _ => G.symm _ _
  pos x hx := by
    change 0<∑ σ : Perms, G.B (perm σ x) (perm σ x)
    exact Finset.sum_pos' (fun σ _ => G.nonneg (perm σ x))
      ⟨1,Finset.mem_univ _,by rw [perm_one];exact G.pos x hx⟩

theorem symmetric_val (G : Energy ℚ Arr) (p q : Arr) :
    (symmetric G).B p q=∑ σ : Perms, G.B (perm σ p) (perm σ q) := rfl

theorem invariant (G : Energy ℚ Arr) (σ : Perms) (p q : Arr) :
    (symmetric G).B (perm σ p) (perm σ q)=(symmetric G).B p q := by
  simp only [symmetric_val,perm_mul]
  exact Equiv.sum_comp (Equiv.mulRight σ) (fun t => G.B (perm t p) (perm t q))

theorem symmetric_adapted (G : Energy ℚ Arr) (h : adapted d G) : adapted d (symmetric G) := by
  intro a i p q
  simp only [symmetric_val,perm_slot,Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ _ => h (σ a) i (perm σ p) (perm σ q)

def pull {X Y : Type} [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
    (G : Energy ℚ Y) (f : X →ₗ[ℚ] Y) (hf : Function.Injective f) : Energy ℚ X where
  B := LinearMap.mk₂ ℚ (fun x y => G.B (f x) (f y))
    (fun _ _ _ => by simp only [map_add,LinearMap.add_apply])
    (fun _ _ _ => by simp only [map_smul,LinearMap.smul_apply])
    (fun _ _ _ => by simp only [map_add])
    (fun _ _ _ => by simp only [map_smul])
  symm x y := G.symm _ _
  pos x hx := G.pos _ (fun h => hx (hf (h.trans (map_zero f).symm)))

end Gap
end
end KSFinal
