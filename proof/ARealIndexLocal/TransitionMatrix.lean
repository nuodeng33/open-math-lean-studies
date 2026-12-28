module

public import ARealIndexLocal.CoordinateField
public import ARealIndexLocal.PolarField

@[expose] public section
namespace MultiplicationBudget.ARealIndexLocal
open Filter Topology Set
noncomputable section

def m11 (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) := (L (1,0)).1
def m12 (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) := (L (0,1)).1
def m21 (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) := (L (1,0)).2
def m22 (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) := (L (0,1)).2

theorem clm_lin2 (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) : L=lin2 (m11 L) (m12 L) (m21 L) (m22 L) := by
  apply ContinuousLinearMap.ext
  intro v
  have hv : v=v.1 • ((1,0):ℝ × ℝ)+v.2 • ((0,1):ℝ × ℝ) := by ext <;> simp
  calc
    L v = L (v.1 • ((1,0):ℝ × ℝ)+v.2 • ((0,1):ℝ × ℝ)) := congrArg L hv
    _ = _ := by rw [map_add,map_smul,map_smul,lin2_apply]; ext <;> simp [m11,m12,m21,m22,mul_comm]

theorem derivative_left_inverse (F G : (ℝ × ℝ) → ℝ × ℝ) (p : ℝ × ℝ)
    (hF : DifferentiableAt ℝ F p) (hG : DifferentiableAt ℝ G (F p))
    (h : ∀ᶠ q in 𝓝 p, G (F q)=q) :
    (fderiv ℝ G (F p)).comp (fderiv ℝ F p)=ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
  have hd := hG.hasFDerivAt.comp p hF.hasFDerivAt
  have he := (hasFDerivAt_id (𝕜:=ℝ) p).congr_of_eventuallyEq h
  exact hd.unique he

theorem derivative_det_ne (F G : (ℝ × ℝ) → ℝ × ℝ) (p : ℝ × ℝ)
    (hF : DifferentiableAt ℝ F p) (hG : DifferentiableAt ℝ G (F p))
    (h : ∀ᶠ q in 𝓝 p, G (F q)=q) :
    det2 (m11 (fderiv ℝ F p)) (m12 (fderiv ℝ F p)) (m21 (fderiv ℝ F p)) (m22 (fderiv ℝ F p))≠0 := by
  let L := fderiv ℝ F p
  let M := fderiv ℝ G (F p)
  have he : M.comp L=ContinuousLinearMap.id ℝ (ℝ × ℝ) := derivative_left_inverse F G p hF hG h
  have hl := clm_lin2 L
  have hm := clm_lin2 M
  have he' : (lin2 (m11 M) (m12 M) (m21 M) (m22 M)).comp (lin2 (m11 L) (m12 L) (m21 L) (m22 L))=ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
    rw [←hm,←hl]; exact he
  rw [lin2_comp] at he'
  have h1 := congrArg (fun f : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) => f (1,0)) he'
  have h2 := congrArg (fun f : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) => f (0,1)) he'
  have h11 := congrArg Prod.fst h1
  have h21 := congrArg Prod.snd h1
  have h12 := congrArg Prod.fst h2
  have h22 := congrArg Prod.snd h2
  simp only [lin2_apply,ContinuousLinearMap.id_apply,mul_one,mul_zero,add_zero,zero_add] at h11 h21 h12 h22
  have hh := det2_comp (m11 M) (m12 M) (m21 M) (m22 M) (m11 L) (m12 L) (m21 L) (m22 L)
  rw [h11,h12,h21,h22] at hh
  intro hz
  change det2 (m11 L) (m12 L) (m21 L) (m22 L)=0 at hz
  rw [hz,mul_zero] at hh
  norm_num [det2] at hh

end
end MultiplicationBudget.ARealIndexLocal
