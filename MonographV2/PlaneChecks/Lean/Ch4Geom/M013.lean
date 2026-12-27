module
public import Ch4Geom.M002
public import Ch4Geom.M012

-- Source BGeneralSeamFinite
section PhysicalPart1
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial
noncomputable section
set_option maxHeartbeats 1000000

/-- Exact normalized finite parameters. The final five coefficients are
chosen from the true prefix span to absorb the divergent fifth shift. -/
def genSeamFiniteNorm (p : PrefixParams) (ρ s x τ : ℝ) (v : Fin 3→ℝ)
    (w : Fin 4→ℝ) (c : Fin 6→ℝ) : Fin 25→ℝ :=
  let b := genBPrefix p
  let l := genSeamLcoords p τ v
  fun i=>match i.val with
  | 9=>l 2 | 10=>l 1 | 11=>l 0
  | 12=>p.eps/τ+x | 13=>p.delta/τ+s-centeredT2 b
  | 14=>1/τ-centeredT4 b | 15=>ρ-centeredT8 b
  | 16=>w 0 | 17=>w 1-centeredT2 b | 18=>w 2-centeredT4 b | 19=>w 3-centeredT8 b
  | 20=>c 1 | 21=>c 2 | 22=>c 3 | 23=>c 4 | 24=>c 5
  | _=>b i

theorem genSeamFinite_centered (p : PrefixParams) (ρ s x τ : ℝ) (v : Fin 3→ℝ)
    (w : Fin 4→ℝ) (c : Fin 6→ℝ) :
    genSeamFiniteNorm p ρ s x τ v w c 0=0 := rfl

theorem genSeamFinite_prefix (p : PrefixParams) (hD : p.D0_drop≠0)
    (ρ s x τ : ℝ) (v : Fin 3→ℝ) (w : Fin 4→ℝ) (c : Fin 6→ℝ) :
    centeredPrefixOfNorm (genSeamFiniteNorm p ρ s x τ v w c)=p :=
  genBPrefix_inverse p hD

theorem genSeamFinite_prefix_basis (p : PrefixParams) (ρ s x τ : ℝ) (v : Fin 3→ℝ)
    (w : Fin 4→ℝ) (c : Fin 6→ℝ) (i : Fin 6) :
    normBasis6 .product20 (genSeamFiniteNorm p ρ s x τ v w c) i=normBasis6 .product20 (genBPrefix p) i := by
  have same (a b : Fin 25 → ℝ)
      (h0 : a 0=b 0) (h1 : a 1=b 1) (h2 : a 2=b 2)
      (h3 : a 3=b 3) (h4 : a 4=b 4) (h5 : a 5=b 5)
      (h6 : a 6=b 6) (h7 : a 7=b 7) (h8 : a 8=b 8) :
      normBasis6 .product20 a=normBasis6 .product20 b := by
    simp only [normBasis6,normT_eq,normH_eq,normQ_eq,normS_eq,normX_eq,
      h0,h1,h2,h3,h4,h5,h6,h7,h8]
  exact congrFun (same (genSeamFiniteNorm p ρ s x τ v w c) (genBPrefix p)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl) i

theorem genSeamFinite_fifth (p : PrefixParams) (hD : p.D0_drop≠0)
    (ρ s x τ : ℝ) (v : Fin 3→ℝ) (w : Fin 4→ℝ) (c : Fin 6→ℝ) :
    normPolyBasis25 .product20 (genSeamFiniteNorm p ρ s x τ v w c) 6=
      M_B_poly p ρ (C (1/τ)*L0_drop p+eplusPoly 0 s x) (genSeamL p τ v) := by
  change nb (genSeamFiniteNorm p ρ s x τ v w c) 6=_
  rw [centered_B_fifth_identity _ (genSeamFinite_centered p ρ s x τ v w c),
    genSeamFinite_prefix p hD]
  have hr : centeredBRho (genSeamFiniteNorm p ρ s x τ v w c)=ρ := by
    change centeredT8 (genBPrefix p)+(ρ-centeredT8 (genBPrefix p))=ρ; ring
  have hp : centeredBPsi (genSeamFiniteNorm p ρ s x τ v w c)=C (1/τ)*L0_drop p+eplusPoly 0 s x := by
    change eplusPoly (centeredT4 (genBPrefix p)+(1/τ-centeredT4 (genBPrefix p))) (centeredT2 (genBPrefix p)+(p.delta/τ+s-centeredT2 (genBPrefix p))) (p.eps/τ+x)=_
    rw [show centeredT4 (genBPrefix p)+(1/τ-centeredT4 (genBPrefix p))=1/τ by ring,
      show centeredT2 (genBPrefix p)+(p.delta/τ+s-centeredT2 (genBPrefix p))=p.delta/τ+s by ring]
    unfold eplusPoly L0_drop
    simp only [div_eq_mul_inv,one_mul,map_add,map_mul,map_zero,zero_mul,zero_add]
    ring
  rw [hr,hp]
  rfl

theorem genSeamFinite_rightFactor (p : PrefixParams) (hD : p.D0_drop≠0)
    (ρ s x τ : ℝ) (v : Fin 3→ℝ) (w : Fin 4→ℝ) (c : Fin 6→ℝ) :
    let a := genSeamFiniteNorm p ρ s x τ v w c
    normT .product20 a+C (a 16)*normX .product20 a+C (a 17)*normS .product20 a+
      C (a 18)*normQ .product20 a+C (a 19)*normH .product20 a=
      T_drop p+genSeamW p w := by
  intro a
  rw [centered_normT _ _ (genSeamFinite_centered p ρ s x τ v w c),
    centered_normQ _ _ (genSeamFinite_centered p ρ s x τ v w c),normX_eq,normS_eq,
    centered_normH _ _ (genSeamFinite_centered p ρ s x τ v w c),genSeamFinite_prefix p hD]
  change T_drop p+C (centeredT8 (genBPrefix p))*H_drop p+C (centeredT4 (genBPrefix p))*Q_poly+
    C (centeredT2 (genBPrefix p))*S_poly+C (w 0)*X+C (w 1-centeredT2 (genBPrefix p))*(X*X)+
    C (w 2-centeredT4 (genBPrefix p))*Q_poly+C (w 3-centeredT8 (genBPrefix p))*H_drop p=_
  unfold genSeamW eplusPoly S_poly
  simp only [map_sub]
  ring

theorem genSeamFinite_sixth (p : PrefixParams) (hD : p.D0_drop≠0)
    (ρ s x τ : ℝ) (v : Fin 3→ℝ) (w : Fin 4→ℝ) (c : Fin 6→ℝ) :
    normPolyBasis25 .product20 (genSeamFiniteNorm p ρ s x τ v w c) 7 =
      (M_B_poly p ρ (C (1/τ)*L0_drop p+eplusPoly 0 s x) (genSeamL p τ v)+
       ∑ j : Fin 6,c j • normBasis6 .product20 (genBPrefix p) j-C (c 0)) *
      (T_drop p+genSeamW p w) := by
  let a := genSeamFiniteNorm p ρ s x τ v w c
  change (normT .product20 a+C (a 16)*normX .product20 a+C (a 17)*normS .product20 a+
    C (a 18)*normQ .product20 a+C (a 19)*normH .product20 a)*
    (normPolyBasis25 .product20 a 6+C (a 20)*normX .product20 a+C (a 21)*normS .product20 a+
      C (a 22)*normQ .product20 a+C (a 23)*normH .product20 a+C (a 24)*normT .product20 a)=_
  rw [genSeamFinite_rightFactor p hD,genSeamFinite_fifth p hD]
  simp only [Fin.sum_univ_six,←smul_eq_C_mul,normBasis6,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,Fin.isValue]
  have he : normX .product20 a=normX .product20 (genBPrefix p) :=
    genSeamFinite_prefix_basis p ρ s x τ v w c 1
  have hs : normS .product20 a=normS .product20 (genBPrefix p) :=
    genSeamFinite_prefix_basis p ρ s x τ v w c 2
  have hq : normQ .product20 a=normQ .product20 (genBPrefix p) :=
    genSeamFinite_prefix_basis p ρ s x τ v w c 3
  have hh : normH .product20 a=normH .product20 (genBPrefix p) :=
    genSeamFinite_prefix_basis p ρ s x τ v w c 4
  have ht : normT .product20 a=normT .product20 (genBPrefix p) :=
    genSeamFinite_prefix_basis p ρ s x τ v w c 5
  rw [he,hs,hq,hh,ht]
  have h20 : a 20=c 1 := rfl
  have h21 : a 21=c 2 := rfl
  have h22 : a 22=c 3 := rfl
  have h23 : a 23=c 4 := rfl
  have h24 : a 24=c 5 := rfl
  rw [h20,h21,h22,h23,h24]
  simp only [smul_eq_C_mul]
  ring

#print axioms genSeamFinite_fifth
#print axioms genSeamFinite_sixth
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart1
