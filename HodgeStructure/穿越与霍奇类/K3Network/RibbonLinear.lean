import RibbonPair
import Mathlib.Algebra.Module.Equiv.Basic

namespace KSRibbon

variable {R : Type} [Ring R] (K V : Type) [CommRing K] [AddCommGroup V] [Module K V]
  [Module R V] [SMulCommClass R K V]

def onePart (q : R) : Submodule K V where
  carrier := {v | q • v=v}
  zero_mem' := smul_zero q
  add_mem' {x y} (hx : q • x=x) (hy : q • y=y) := by
    change q • (x+y)=x+y
    rw [smul_add,hx,hy]
  smul_mem' t v (hv : q • v=v) := by
    change q • (t • v)=t • v
    rw [smul_comm q,hv]

def twoPart (a b c d : R) : Submodule K (V×V) where
  carrier := {v | a • v.1+b • v.2=v.1 ∧ c • v.1+d • v.2=v.2}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    obtain ⟨ha,hb⟩ := hx
    obtain ⟨hc,hd⟩ := hy
    simp only [Set.mem_ofPred_eq,Prod.fst_add,Prod.snd_add,smul_add]
    rw [add_add_add_comm,ha,hc,add_add_add_comm (c • x.1),hb,hd]
    exact ⟨rfl,rfl⟩
  smul_mem' t v hv := by
    obtain ⟨ha,hb⟩ := hv
    simp only [Set.mem_ofPred_eq,Prod.smul_fst,Prod.smul_snd,smul_comm _ t,
       ← smul_add,ha,hb,and_self]

variable {K V}
variable {q a b c d r s m n : R}

theorem to_two (h : Split q a b c d r s m n) (v : onePart K V q) :
    (m • v.val,n • v.val) ∈ twoPart K V a b c d := by
  have hv : q • v.val=v.val := v.property
  constructor
  · change a • (m • v.val)+b • (n • v.val)=m • v.val
    rw [← h.ul,← h.ur,mul_smul,mul_smul,← smul_add,
       ← mul_smul,← mul_smul,← add_smul,h.main,hv]
  · change c • (m • v.val)+d • (n • v.val)=n • v.val
    rw [← h.ll,← h.lr,mul_smul,mul_smul,← smul_add,
       ← mul_smul,← mul_smul,← add_smul,h.main,hv]

theorem to_one (h : Split q a b c d r s m n) (v : twoPart K V a b c d) :
    r • v.val.1+s • v.val.2 ∈ onePart K V q := by
  change q • (r • v.val.1+s • v.val.2) = _
  rw [smul_add,← mul_smul,← mul_smul,h.fix₀,h.fix₁]

def split_equiv (h : Split q a b c d r s m n) :
    onePart K V q ≃ₗ[K] twoPart K V a b c d where
  toFun v := ⟨_,to_two h v⟩
  invFun v := ⟨_,to_one h v⟩
  left_inv v := by
    apply Subtype.ext
    change r • (m • v.val)+s • (n • v.val)=v.val
    rw [← mul_smul,← mul_smul,← add_smul,h.main]
    exact v.property
  right_inv v := by
    apply Subtype.ext
    change (m • (r • v.val.1+s • v.val.2),n • (r • v.val.1+s • v.val.2))=v.val
    simp only [smul_add,← mul_smul,h.ul,h.ur,h.ll,h.lr]
    exact Prod.ext v.property.1 v.property.2
  map_add' v w := by
    apply Subtype.ext
    exact Prod.ext (smul_add m v.val w.val) (smul_add n v.val w.val)
  map_smul' t v := by
    apply Subtype.ext
    exact Prod.ext (smul_comm m t v.val) (smul_comm n t v.val)

end KSRibbon