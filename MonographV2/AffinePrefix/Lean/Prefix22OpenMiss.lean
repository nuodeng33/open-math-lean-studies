import Prefix22Uniform
import Prefix22Ingress
import StructureCompetition.PrefixFamilies.Domain
noncomputable section
open Polynomial StructureCompetition.PrefixFamilies StructureCompetition.PencilSelection
namespace MF25.Prefix22
def wb : Poly := X^11+X^9+X^2
def rb : Poly := -X^10-X^9+X^3
def yb := wb^2-rb
theorem wb_spec : wb.Monic ∧ wb.natDegree=11 := by
  have cap : wb.natDegree≤11 := by unfold wb;compute_degree!
  have head : wb.coeff 11=1 := by norm_num [wb,coeff_X_pow]
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one _ cap head,
    natDegree_eq_of_le_of_coeff_ne_zero cap (head.trans_ne one_ne_zero)⟩
theorem base_spec : yb.Monic ∧ yb.natDegree=22 ∧ RootAtInfinity 11 yb wb := by
  have small : rb.natDegree < 11 := by unfold rb; compute_degree!
  obtain ⟨hm,hd⟩:=wb_spec
  have top : (wb^2).natDegree=22 := by rw [natDegree_pow,hd]
  have lo : rb.natDegree < (wb^2).natDegree := by omega
  refine ⟨(hm.pow 2).sub_of_left (degree_lt_degree lo),(natDegree_sub_eq_left_of_natDegree_lt lo).trans top,
    hm,hd,?_⟩
  simpa [yb] using small
abbrev V3 := Fin 3 → ℝ
def coords (θ : Parameters) : V3 := ![θ.u,θ.v,θ.w]
theorem base_coord : (⟨(0:V3),wb.coeff,rb.coeff⟩:Pt)=base := by
  simp only [base,Prod.mk.injEq]
  refine ⟨rfl,?_,?_⟩
  · funext i
    by_cases hi : i≤11
    · interval_cases i <;> norm_num [wb,coeff_X_pow]
    · simp [wb,coeff_X_pow,show i≠11 by omega,show i≠9 by omega,show i≠2 by omega]
  · funext i
    by_cases hi : i≤10
    · interval_cases i <;> norm_num [rb,coeff_X_pow]
    · simp [rb,coeff_X_pow,show i≠10 by omega,show i≠9 by omega,show i≠3 by omega]

theorem inormal {θ : Parameters} {x : domain 22} {p : Poly} (d : p.natDegree=22)
    (hx : vector 22 p=x.val) (run : runs θ 2 p) : runs θ 2 (normalizedTarget x) := by
  have eq : polynomial x.val=p := by
    ext i
    by_cases h : i<23
    · have hh := polynomial_coeff x.val ⟨i,h⟩
      exact hh.trans (congrFun hx.symm ⟨i,h⟩)
    have q := (polynomial_degree x.property).1
    rw [coeff_eq_zero_of_natDegree_lt (by omega : (polynomial x.val).natDegree < i),
      coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < i)]
  obtain ⟨S,pr,out⟩:=run
  exact ⟨S,pr,by rw [normalizedTarget,eq];exact mul_C_mem _ out⟩

theorem small_menu_miss :
    ∃ U : Set (VectorAt 22), IsOpen U ∧ U.Nonempty ∧ U⊆domain 22 ∧
    ∃ B : Set V3, IsOpen B ∧ 0∈B ∧
      ∀ (x : VectorAt 22), x∈U → ∀ θ : Parameters, coords θ∈B → x∉image {θ} 2 22 := by
  obtain ⟨U,uo,ub,ue⟩:=joint_neighborhood
  obtain ⟨V,cv,root⟩ := continuous_root (s:=11) (by decide) (normalized_continuous 22)
    (fun x => (normalized_spec x (by decide)).1) (fun x => (normalized_spec x (by decide)).2)
  have cr := cv.square.sub (normalized_continuous 22)
  let G : domain 22 × V3 → Pt := fun q => ⟨q.2,(V q.1).coeff,((V q.1)^2-normalizedTarget q.1).coeff⟩
  have cg : Continuous G := by
    exact continuous_snd.prodMk (((continuous_pi fun i => cv i).comp continuous_fst).prodMk
      ((continuous_pi fun i => cr i).comp continuous_fst))
  obtain ⟨m,d,rootb⟩:=base_spec
  obtain ⟨x₀,h₀⟩:=ordinary_point d m
  have ew := (root x₀).unique (h₀ ▸ rootb)
  have at₀ : G (x₀,0)=base := by
    change (⟨0,(V x₀).coeff,((V x₀)^2-normalizedTarget x₀).coeff⟩ : Pt)=base
    rw [ew,h₀,yb,sub_sub_cancel]; exact base_coord
  have hmem : (x₀,0) ∈ G ⁻¹' U := by change G (x₀,0) ∈ U; rwa [at₀]
  obtain ⟨A,B,ao,bo,ax,be,sub⟩:=isOpen_prod_iff.mp (uo.preimage cg) x₀ 0 hmem
  refine ⟨Subtype.val '' A,(domain_open _).isOpenMap_subtypeVal _ ao,⟨_,x₀,ax,rfl⟩,
    Set.image_subset_iff.mpr (fun x _ => x.property), B,bo,be,?_⟩
  rintro _ ⟨x,hin,rfl⟩ θ hb ⟨p,dp,_,⟨θ',eq,run⟩,ev⟩
  have eθ : θ'=θ := eq
  subst θ'
  have pos := ue (G (x,coords θ)) (sub ⟨hin,hb⟩)
  obtain ⟨m',d'⟩:=normalized_spec x (by decide)
  obtain ⟨raw⟩:=run_raw m' d' (root x) pos.1 (inormal dp ev run)
  obtain ⟨T,ht,bad⟩:=raw.compact
  exact pos.2 raw.z T ht bad
#print axioms small_menu_miss
end MF25.Prefix22
