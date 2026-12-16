import ParityChartPolyHomogeneous

/-! The physical positive and full negative zero-radius maps are genuine projective
maps at every fixed positive step. In particular the representing matrices are invertible. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed
attribute [local irreducible] pattern

def hblock (q t : ℝ) (G : Plane) (l : Plane →L[ℝ] ℝ) : HMatrix :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => (q*v.1-t*l v.2,v.2+v.1 • G)
      map_add' := by
        intro x y
        apply Prod.ext
        · simp only [Prod.fst_add,Prod.snd_add,map_add]; ring
        · simp only [Prod.fst_add,Prod.snd_add,add_smul]; abel
      map_smul' := by
        intro a x
        apply Prod.ext
        · simp only [Prod.smul_fst,Prod.smul_snd,map_smul,smul_eq_mul, RingHom.id_apply]
          ring
        · simp only [Prod.smul_fst,Prod.smul_snd,RingHom.id_apply,smul_add,smul_smul,smul_eq_mul] }

theorem hblock_apply (q t : ℝ) (G : Plane) (l : Plane →L[ℝ] ℝ) (v : HPlane) :
    hblock q t G l v = (q*v.1-t*l v.2,v.2+v.1 • G) := rfl

theorem hblock_inj {q t : ℝ} {G : Plane} {l : Plane →L[ℝ] ℝ} (hq : q+t*l G ≠ 0) :
    Function.Injective (hblock q t G l) := by
  intro x y he
  have h : hblock q t G l (x-y)=0 := by rw [map_sub,he,sub_self]
  rw [hblock_apply] at h
  have hr : q*(x.1-y.1)-t*l (x.2-y.2)=0 := congrArg Prod.fst h
  have hv : x.2-y.2+(x.1-y.1) • G=0 := congrArg Prod.snd h
  have hx : x.2-y.2=-(x.1-y.1) • G := by
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left hv
  rw [hx,map_smul,smul_eq_mul] at hr
  have hy : (q+t*l G)*(x.1-y.1)=0 := by linarith only [hr]
  have hs := sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left hq)
  apply Prod.ext hs
  exact sub_eq_zero.mp (by rw [hs,sub_self,neg_zero,zero_smul] at hx; exact hx)

def hplaneE (b : OrthonormalBasis (Fin 3) ℝ E3) : Plane →L[ℝ] E3 :=
  LinearMap.toContinuousLinearMap
    { toFun := planeE b
      map_add' := by intro x y; simp only [planeE,Prod.fst_add,Prod.snd_add,add_smul]; abel
      map_smul' := by intro a x; simp only [planeE,RingHom.id_apply,Prod.smul_fst,Prod.smul_snd,
        smul_eq_mul,smul_add,smul_smul] }

def hcov (b : OrthonormalBasis (Fin 3) ℝ E3) (v : E3) : Plane →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => ⟪v,hplaneE b x⟫
      map_add' := by intro x y; rw [map_add,inner_add_right]
      map_smul' := by intro a x; rw [map_smul,real_inner_smul_right,RingHom.id_apply,smul_eq_mul] }

theorem hcov_apply (b : OrthonormalBasis (Fin 3) ℝ E3) (v : E3) (x : Plane) :
    hcov b v x = ⟪v,planeE b x⟫ := rfl

def halfMat (η : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3) (m : Choice) (σ s : ℝ) : HMatrix :=
  hblock (qRay s) (σ*(sideScale η)^2) (σ • fixedGradient b m)
    (hcov b (planeE b (fixedGradient b m)))

theorem halfMat_den (η : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3)
    (m : Choice) (σ s : ℝ) (x : Plane) :
    projDen (halfMat η b m σ s) x=idealRate η b m σ s x := by
  simp [projDen,halfMat,hblock_apply,hpoint,hcov_apply,idealRate]

theorem halfMat_map (η : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3)
    (m : Choice) (σ s : ℝ) (x : Plane) :
    projMap (halfMat η b m σ s) x=idealStep η b m σ s x := by
  rw [projMap,halfMat_den,idealStep]
  simp [projNum,halfMat,hblock_apply,hpoint]

theorem halfMat_inj (η : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3)
    (m : Choice) (σ : ℝ) {s : ℝ} (hq : 0<qRay s) :
    Function.Injective (halfMat η b m σ s) := by
  apply hblock_inj
  rw [map_smul,smul_eq_mul,hcov_apply,real_inner_self_eq_norm_sq]
  have h : 0 ≤ σ*(sideScale η)^2*(σ * ‖planeE b (fixedGradient b m)‖^2) := by
    calc
      _ = σ^2*(sideScale η)^2*‖planeE b (fixedGradient b m)‖^2 := by ring
      _ ≥ 0 := by positivity
  exact (add_pos_of_pos_of_nonneg hq h).ne'

def halfEquiv (η : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3) (m : Choice)
    (σ : ℝ) {s : ℝ} (hq : 0<qRay s) : HPlane ≃L[ℝ] HPlane :=
  (LinearEquiv.ofBijective (halfMat η b m σ s).toLinearMap
    ⟨halfMat_inj η b m σ hq,LinearMap.injective_iff_surjective.mp (halfMat_inj η b m σ hq)⟩).toContinuousLinearEquiv

def pairEquiv (η : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3) (m : Choice)
    {s : ℝ} (hq : 0<qRay s) : HPlane ≃L[ℝ] HPlane :=
  (halfEquiv η b m 1 hq).trans (halfEquiv η b Length827Bridge.full (-1) hq)

theorem pairEquiv_map {η : ℝ} (hη : 0<η) {b : OrthonormalBasis (Fin 3) ℝ E3}
    (hb : b 0=unitAxis) (m : Choice) {s : ℝ} (hq : 0<qRay s) (x : Plane)
    (h₁ : idealRate η b m 1 s x ≠ 0)
    (h₂ : idealRate η b Length827Bridge.full (-1) s (idealStep η b m 1 s x) ≠ 0) :
    projMap (pairEquiv η b m hq).toContinuousLinearMap x=pairPlane η b m (0,s,x) := by
  change projMap ((halfMat η b Length827Bridge.full (-1) s).comp (halfMat η b m 1 s)) x = _
  have h₁' : projDen (halfMat η b m 1 s) x ≠ 0 := by rwa [halfMat_den]
  have h₂' : projDen (halfMat η b Length827Bridge.full (-1) s) (projMap (halfMat η b m 1 s) x) ≠ 0 := by
    rwa [halfMat_den,halfMat_map]
  rw [proj_comp_map h₁' h₂',halfMat_map,halfMat_map,pairPlane,pair_at_zero hη hb]

theorem pairEquiv_den {η : ℝ} (b : OrthonormalBasis (Fin 3) ℝ E3)
    (m : Choice) {s : ℝ} (hq : 0<qRay s) (x : Plane)
    (h₁ : idealRate η b m 1 s x ≠ 0) :
    projDen (pairEquiv η b m hq).toContinuousLinearMap x =
      idealRate η b m 1 s x*idealRate η b Length827Bridge.full (-1) s (idealStep η b m 1 s x) := by
  change projDen ((halfMat η b Length827Bridge.full (-1) s).comp (halfMat η b m 1 s)) x = _
  have h₁' : projDen (halfMat η b m 1 s) x ≠ 0 := by rwa [halfMat_den]
  rw [proj_comp_den h₁',halfMat_map,halfMat_den,halfMat_den]

#print axioms pairEquiv_map
#print axioms pairEquiv_den


end MAIS.CoinLine.ParityChart
