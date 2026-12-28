import ChamberCoordinates
import StructureCompetition.SevenMarks.Centered

namespace Chapter10.WeakJacobian.Paper.Pert
open Matrix Filter Topology Polynomial
open StructureCompetition.PencilSelection StructureCompetition.SignedGluing StructureCompetition.SevenMarks
open scoped Polynomial
noncomputable section
set_option linter.unusedSimpArgs false

theorem prefix_heads (P Q : Prefix) (hu : P.U = Q.U) :
    P.h6 = Q.h6 ∧ P.h5 = Q.h5 := by
  have hp : P.H ∈ Q.U := by rw [←hu]; exact H_mem P
  obtain ⟨v,hv,a,he⟩ := mem_augment.mp hp
  have hd : v.natDegree ≤ 4 := program_degree program_early v hv
  have hcoeff (k : ℕ) (hk : 4 < k) : v.coeff k=0 := coeff_eq_zero_of_natDegree_lt (hd.trans_lt hk)
  have h8 := congrArg (fun p : ℝ[X] => p.coeff 8) he
  have h6 := congrArg (fun p : ℝ[X] => p.coeff 6) he
  have h5 := congrArg (fun p : ℝ[X] => p.coeff 5) he
  simp only [coeff_add,hcoeff 8 (by decide),hcoeff 6 (by decide),hcoeff 5 (by decide),
    zero_add,smul_eq_mul,Prefix.H,coeff_X_pow,coeff_C_mul,coeff_X] at h8 h6 h5
  norm_num at h8 h6 h5
  rw [h8,one_mul] at h6 h5
  exact ⟨h6.symm,h5.symm⟩

theorem output_heads (d : StructureCompetition.SevenMarks.Data) (h : d.P.h ≠ 0) :
    d.Y.coeff 42 = 4*d.P.h6+3*d.P.d ∧
    d.Y.coeff 41 = 4*d.P.h5+3*d.P.e := by
  obtain ⟨hs,hf,hg⟩ := d.weak h
  have upper : d.F ∈ alignedRows 6 0 := by
    have eq := (alignedRows 6 0).add_mem
      (aligned_mono (i:=5) (j:=6) (by decide) (weak_head_F hs hf))
      (aligned_mul (i:=3) (j:=3) (by decide) (by decide) d.P.topBlock.1 d.P.topBlock.1)
    rwa [sub_add_cancel] at eq
  have lower : d.G ∈ alignedRows 5 0 := by
    have eq := (alignedRows 5 0).add_mem
      (aligned_mono (i:=4) (j:=5) (by decide) (weak_head_G hs hg))
      (aligned_mul (i:=3) (j:=2) (by decide) (by decide) d.P.topBlock.1 d.P.octBlock.1)
    rwa [sub_add_cancel] at eq
  have mF : MonicBlock 6 d.F := ⟨upper,hs.topF⟩
  have mG : MonicBlock 5 d.G := ⟨lower,hs.topG⟩
  have hFG := logDrops_mul (i:=6) (j:=5) (by decide) (by decide) mF mG
  have hY : d.Y-d.F*d.G ∈ alignedRows 10 0 := by
    rw [Data.Y,add_sub_cancel_left]
    exact aligned_lower (bounded_V d.P) (by decide) (old_value_mem d.P d.oldY)
  have hY' := logDrops_eq (k:=10) (by decide) hY
  obtain ⟨hF,hG,hT⟩ := weak_drops hs hf hg
  rw [hFG,hF,hG,hT,(prefix_drops d.P).1,(prefix_drops d.P).2] at hY'
  have a := congrArg Prod.fst hY'
  have b := congrArg (fun t : Drops => t.2.1) hY'
  simp only [logDrops,logRows,head_coeff,revAt_le (by decide : 2 ≤ 44),revAt_le (by decide : 3 ≤ 44),
    Prod.fst_add,Prod.snd_add,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub] at a b
  exact ⟨by linarith,by linarith⟩

theorem coords_eq_of_space (x y : Raw45) (hx : (rawData x).P.h ≠ 0)
    (hy : (rawData y).P.h ≠ 0)
    (hout : (rawData x).ordinary = (rawData y).ordinary)
    (hu : (rawData x).P.U = (rawData y).P.U) :
    coords x = coords y := by
  have ⟨a,b⟩ := prefix_heads _ _ hu
  have ⟨h1,h2⟩ := output_heads _ hx
  have ⟨h3,h4⟩ := output_heads _ hy
  have hr := congrFun hout (42:Fin 43)
  have hs := congrFun hout (41:Fin 43)
  change (rawData x).Y.coeff 42 = (rawData y).Y.coeff 42 at hr
  change (rawData x).Y.coeff 41 = (rawData y).Y.coeff 41 at hs
  have e1 : x 0=y 0 := by
    change x 2=y 2 at a
    change (rawData x).Y.coeff 42=4*x 2+3*x 0 at h1
    change (rawData y).Y.coeff 42=4*y 2+3*y 0 at h3
    linarith
  have e2 : x 1=y 1 := by
    change x 3=y 3 at b
    change (rawData x).Y.coeff 41=4*x 3+3*x 1 at h2
    change (rawData y).Y.coeff 41=4*y 3+3*y 1 at h4
    linarith
  funext k
  by_cases h : k.val<43
  · simpa [coords,h,Data.ordinary] using congrFun hout ⟨k.val,h⟩
  · by_cases h' : k.val=43 <;> simp [coords,h,h',e1,e2]

theorem local_space_injective :
    ∃ U : Set Raw45, U ∈ 𝓝 baseR ∧ ∀ x ∈ U, ∀ y ∈ U,
      (rawData x).ordinary=(rawData y).ordinary →
      ((rawData x).P.U=(rawData y).P.U ↔ x=y) := by
  obtain ⟨g,_,_,hg⟩ := coords_local_inverse
  have hc : Continuous (fun x : Raw45 => (rawData x).P.h) := by
    simp only [rawData,rawPrefix,Prefix.h,Prefix.u,Prefix.v]; fun_prop
  have hh0 : (rawData baseR).P.h≠0 := by rw [actual_base]; exact Example.h true
  let U : Set Raw45 := {x | (rawData x).P.h≠0 ∧ g (coords x)=x}
  have hu : U ∈ 𝓝 baseR := (hc.continuousAt.eventually (isOpen_ne.mem_nhds hh0)).and hg
  refine ⟨U,hu,?_⟩
  intro x hx y hy hout
  change (rawData x).P.h≠0 ∧ g (coords x)=x at hx
  change (rawData y).P.h≠0 ∧ g (coords y)=y at hy
  constructor
  · intro he
    rw [←hx.2,←hy.2,coords_eq_of_space x y hx.1 hy.1 hout he]
  · intro he
    rw [he]

#print axioms local_space_injective
end
end Chapter10.WeakJacobian.Paper.Pert
