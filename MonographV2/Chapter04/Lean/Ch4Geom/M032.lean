module
public import Ch4Geom.M031

-- Source DropUnion.CHalfSpaceMembership
section PhysicalPart1
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section

def cNcoeff (k:Fin 4→ℝ) (τ:ℝ) (i:Fin 4) : ℝ :=
  Real.sqrt τ*k i+if i=0 then (Real.sqrt τ)⁻¹ else 0

def cHalfNorm (u:Fin 25→ℝ) (v k:Fin 4→ℝ) (a:Fin 5→ℝ) (b:Fin 3→ℝ) (τ:ℝ) : Fin 25→ℝ :=
  ![u 0,u 1,u 2,u 3,u 4,u 5,u 6,u 7,u 8,
    v 0+cNcoeff k τ 0,v 1+cNcoeff k τ 1,v 2+cNcoeff k τ 2,v 3+cNcoeff k τ 3,
    v 0-cNcoeff k τ 0,v 1-cNcoeff k τ 1,v 2-cNcoeff k τ 2,v 3-cNcoeff k τ 3,
    b 0,b 1,b 2,a 0,a 1+(Real.sqrt τ)⁻¹^2,a 2,a 3,a 4]

lemma cHalfNorm_first6 (u:Fin 25→ℝ) (v k:Fin 4→ℝ) (a:Fin 5→ℝ) (b:Fin 3→ℝ) (τ:ℝ)
    (i:Fin 8) (hi:i.val<6) :
    normPolyBasis25 .product24 (cHalfNorm u v k a b τ) i=normPolyBasis25 .product24 u i := by
  let rows (a b c d e f : ℝ[X]) (i : Fin 8) : ℝ[X] := match i.val with
    | 0 => 1 | 1 => X | 2 => a | 3 => b | 4 => c | 5 => d | 6 => e | _ => f
  let front (u : Fin 25 → ℝ) (e f : ℝ[X]) :=
    let a : ℝ[X] := X * X
    let B : ℝ[X] := X ^ 4 + C (u 0) * X ^ 3
    let C8 : ℝ[X] := B * B + C (u 1) * (a * B) + C (u 2) * (X * B) + C (u 3) * X ^ 3
    let D12 : ℝ[X] := (B + C (u 4) * X + C (u 5) * a) *
      (C8 + C (u 6) * X + C (u 7) * a + C (u 8) * B)
    rows a B C8 D12 e f
  have initial (a b c d e f g h : ℝ[X]) : rows a b c d e f i = rows a b c d g h i := by
    fin_cases i <;> first | rfl | norm_num at hi
  have rep (u : Fin 25 → ℝ) : ∃ e f, normPolyBasis25 .product24 u = front u e f := by
    let a : ℝ[X] := X * X
    let B : ℝ[X] := X ^ 4 + C (u 0) * X ^ 3
    let C8 : ℝ[X] := B * B + C (u 1) * (a * B) + C (u 2) * (X * B) + C (u 3) * X ^ 3
    let D12 : ℝ[X] := (B + C (u 4) * X + C (u 5) * a) *
      (C8 + C (u 6) * X + C (u 7) * a + C (u 8) * B)
    let E24 : ℝ[X] := (D12 + C (u 9) * X + C (u 10) * a + C (u 11) * B + C (u 12) * C8) *
      (D12 + C (u 13) * X + C (u 14) * a + C (u 15) * B + C (u 16) * C8)
    let F32 : ℝ[X] := (C8 + C (u 17) * X + C (u 18) * a + C (u 19) * B) *
      (E24 + C (u 20) * X + C (u 21) * a + C (u 22) * B + C (u 23) * C8 + C (u 24) * D12)
    exact ⟨E24,F32,rfl⟩
  have agree (x y : Fin 25 → ℝ) (e f : ℝ[X])
      (h0 : x 0=y 0) (h1 : x 1=y 1) (h2 : x 2=y 2)
      (h3 : x 3=y 3) (h4 : x 4=y 4) (h5 : x 5=y 5)
      (h6 : x 6=y 6) (h7 : x 7=y 7) (h8 : x 8=y 8) :
      front x e f = front y e f := by
    simp only [front,h0,h1,h2,h3,h4,h5,h6,h7,h8]
  let w := cHalfNorm u v k a b τ
  obtain ⟨e,f,hw⟩ := rep w
  obtain ⟨g,h,hu⟩ := rep u
  have hx := agree w u e f rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have step : front u e f i = front u g h i := by
    unfold front
    exact initial _ _ _ _ _ _ g h
  exact (congrFun (hw.trans hx) i).trans (step.trans (congrFun hu i).symm)

lemma cLow8_add (u:Fin 25→ℝ) (v k:Fin 4→ℝ) :
    cLow8 u (v+k)=cLow8 u v+cLow8 u k := by
  unfold cLow8 normLower3
  simp only [Pi.add_apply,map_add]; ring

lemma cLow8_sub (u:Fin 25→ℝ) (v k:Fin 4→ℝ) :
    cLow8 u (v-k)=cLow8 u v-cLow8 u k := by
  unfold cLow8 normLower3
  simp only [Pi.sub_apply,map_sub]; ring

lemma cLow8_ncoeff (u:Fin 25→ℝ) (k:Fin 4→ℝ) (τ:ℝ) :
    cLow8 u (cNcoeff k τ)=C (Real.sqrt τ)*cLow8 u k+C ((Real.sqrt τ)⁻¹)*X := by
  unfold cLow8 normLower3 cNcoeff
  simp only [map_add,map_mul,show (1:Fin 4)≠0 by decide,show (2:Fin 4)≠0 by decide,
    show (3:Fin 4)≠0 by decide,ite_true,ite_false,add_zero]
  rw [normX_eq]; ring

/-- Algebraic fifth gate identity, retaining the literal original gate slots. -/
lemma cHalfNorm_fifth (u:Fin 25→ℝ) (v k:Fin 4→ℝ) (a:Fin 5→ℝ) (b:Fin 3→ℝ) (τ:ℝ) :
    normPolyBasis25 .product24 (cHalfNorm u v k a b τ) 6 =
    (normT .product24 u+cLow8 u (v+cNcoeff k τ))*
      (normT .product24 u+cLow8 u (v-cNcoeff k τ)) := by
  have top (z : Fin 25 → ℝ) : normPolyBasis25 .product24 z 6 =
    (normT .product24 z+C (z 9)*normX .product24 z+C (z 10)*normS .product24 z+
      C (z 11)*normQ .product24 z+C (z 12)*normH .product24 z)*
    (normT .product24 z+C (z 13)*normX .product24 z+C (z 14)*normS .product24 z+
      C (z 15)*normQ .product24 z+C (z 16)*normH .product24 z) := by
    let rows (a b c d e f : ℝ[X]) (i : Fin 8) : ℝ[X] := match i.val with
      | 0 => 1 | 1 => X | 2 => a | 3 => b | 4 => c | 5 => d | 6 => e | _ => f
    let statement (r : Fin 8 → ℝ[X]) : Prop := r 6 =
      (r 5+C (z 9)*r 1+C (z 10)*r 2+
        C (z 11)*r 3+C (z 12)*r 4)*
      (r 5+C (z 13)*r 1+C (z 14)*r 2+
        C (z 15)*r 3+C (z 16)*r 4)
    have law (a B C8 D12 F32 : ℝ[X]) :
      let E24 : ℝ[X] := (D12 + C (z 9) * X + C (z 10) * a + C (z 11) * B + C (z 12) * C8) *
        (D12 + C (z 13) * X + C (z 14) * a + C (z 15) * B + C (z 16) * C8)

      statement (rows a B C8 D12 E24 F32) := by
      rfl
    let a : ℝ[X] := X * X
    let B : ℝ[X] := X ^ 4 + C (z 0) * X ^ 3
    let C8 : ℝ[X] := B * B + C (z 1) * (a * B) + C (z 2) * (X * B) + C (z 3) * X ^ 3
    let D12 : ℝ[X] := (B + C (z 4) * X + C (z 5) * a) *
      (C8 + C (z 6) * X + C (z 7) * a + C (z 8) * B)
    let E24 : ℝ[X] := (D12 + C (z 9) * X + C (z 10) * a + C (z 11) * B + C (z 12) * C8) *
      (D12 + C (z 13) * X + C (z 14) * a + C (z 15) * B + C (z 16) * C8)
    let F32 : ℝ[X] := (C8 + C (z 17) * X + C (z 18) * a + C (z 19) * B) *
      (E24 + C (z 20) * X + C (z 21) * a + C (z 22) * B + C (z 23) * C8 + C (z 24) * D12)
    have iden : normPolyBasis25 .product24 z = rows a B C8 D12 E24 F32 := rfl
    change statement (normPolyBasis25 .product24 z)
    rw [iden]
    exact law a B C8 D12 F32
  let w := cHalfNorm u v k a b τ
  change normPolyBasis25 .product24 w 6 = _
  rw [top]
  have hX : normX .product24 w=normX .product24 u := cHalfNorm_first6 u v k a b τ 1 (by decide)
  have hS : normS .product24 w=normS .product24 u := cHalfNorm_first6 u v k a b τ 2 (by decide)
  have hQ : normQ .product24 w=normQ .product24 u := cHalfNorm_first6 u v k a b τ 3 (by decide)
  have hH : normH .product24 w=normH .product24 u := cHalfNorm_first6 u v k a b τ 4 (by decide)
  have hT : normT .product24 w=normT .product24 u := cHalfNorm_first6 u v k a b τ 5 (by decide)
  rw [hX,hS,hQ,hH,hT]
  rw [show w 9=v 0+cNcoeff k τ 0 from rfl]
  rw [show w 10=v 1+cNcoeff k τ 1 from rfl]
  rw [show w 11=v 2+cNcoeff k τ 2 from rfl]
  rw [show w 12=v 3+cNcoeff k τ 3 from rfl]
  rw [show w 13=v 0-cNcoeff k τ 0 from rfl]
  rw [show w 14=v 1-cNcoeff k τ 1 from rfl]
  rw [show w 15=v 2-cNcoeff k τ 2 from rfl]
  rw [show w 16=v 3-cNcoeff k τ 3 from rfl]
  unfold cLow8 normLower3
  simp only [Pi.add_apply,Pi.sub_apply,add_assoc]

lemma cHalfP_mod_actual (u:Fin 25→ℝ) (v k:Fin 4→ℝ) (a:Fin 5→ℝ) (b:Fin 3→ℝ) {τ:ℝ}
    (hτ:0<τ) :
    cHalfP u v k τ=normPolyBasis25 .product24 (cHalfNorm u v k a b τ) 6+
      C ((Real.sqrt τ)⁻¹^2)*normS .product24 u := by
  rw [cHalfNorm_fifth,cLow8_add,cLow8_sub,cLow8_ncoeff,normS_eq]
  unfold cHalfP
  have hq : (Real.sqrt τ)^2=τ := Real.sq_sqrt hτ.le
  have hp : Real.sqrt τ*(Real.sqrt τ)⁻¹=1 := mul_inv_cancel₀ (Real.sqrt_pos.2 hτ).ne'
  calc
    _ = (normT .product24 u+cLow8 u v)^2-
      C 2*(X*cLow8 u k)-C ((Real.sqrt τ)^2)*(cLow8 u k)^2 := by rw [hq]
    _ = _ := by
      have hcross : C (Real.sqrt τ)*C ((Real.sqrt τ)⁻¹)=1 := by rw [←map_mul,hp,map_one]
      rw [map_pow,map_pow]
      have hh : (C (Real.sqrt τ)*cLow8 u k+C ((Real.sqrt τ)⁻¹)*X)^2=
          C (Real.sqrt τ)^2*(cLow8 u k)^2+
            (2:ℝ[X])*(C (Real.sqrt τ)*C ((Real.sqrt τ)⁻¹))*(X*cLow8 u k)+
            C ((Real.sqrt τ)⁻¹)^2*(X*X) := by ring
      rw [show (normT .product24 u+(cLow8 u v+(C (Real.sqrt τ)*cLow8 u k+C ((Real.sqrt τ)⁻¹)*X)))*
          (normT .product24 u+(cLow8 u v-(C (Real.sqrt τ)*cLow8 u k+C ((Real.sqrt τ)⁻¹)*X))) =
          (normT .product24 u+cLow8 u v)^2-(C (Real.sqrt τ)*cLow8 u k+C ((Real.sqrt τ)⁻¹)*X)^2 by ring,
        hh,hcross,mul_one,map_ofNat]
      ring

lemma cHalfNorm_last (u:Fin 25→ℝ) (v k:Fin 4→ℝ) (a:Fin 5→ℝ) (b:Fin 3→ℝ) {τ:ℝ}
    (hτ:0<τ) :
    normPolyBasis25 .product24 (cHalfNorm u v k a b τ) 7=cHalfZ u v k a b τ := by
  have top (z : Fin 25 → ℝ) : normPolyBasis25 .product24 z 7 =
    (normH .product24 z+C (z 17)*normX .product24 z+C (z 18)*normS .product24 z+
      C (z 19)*normQ .product24 z)*
    (normPolyBasis25 .product24 z 6+C (z 20)*normX .product24 z+C (z 21)*normS .product24 z+
      C (z 22)*normQ .product24 z+C (z 23)*normH .product24 z+C (z 24)*normT .product24 z) := by
    let rows (a b c d e f : ℝ[X]) (i : Fin 8) : ℝ[X] := match i.val with
      | 0 => 1 | 1 => X | 2 => a | 3 => b | 4 => c | 5 => d | 6 => e | _ => f
    let statement (r : Fin 8 → ℝ[X]) : Prop := r 7 =
      (r 4+C (z 17)*r 1+C (z 18)*r 2+
        C (z 19)*r 3)*
      (r 6+C (z 20)*r 1+C (z 21)*r 2+
        C (z 22)*r 3+C (z 23)*r 4+C (z 24)*r 5)
    have law (a B C8 D12 E24 : ℝ[X]) :
      let F32 : ℝ[X] := (C8 + C (z 17) * X + C (z 18) * a + C (z 19) * B) *
        (E24 + C (z 20) * X + C (z 21) * a + C (z 22) * B + C (z 23) * C8 + C (z 24) * D12)
      statement (rows a B C8 D12 E24 F32) := by
      rfl
    let a : ℝ[X] := X * X
    let B : ℝ[X] := X ^ 4 + C (z 0) * X ^ 3
    let C8 : ℝ[X] := B * B + C (z 1) * (a * B) + C (z 2) * (X * B) + C (z 3) * X ^ 3
    let D12 : ℝ[X] := (B + C (z 4) * X + C (z 5) * a) *
      (C8 + C (z 6) * X + C (z 7) * a + C (z 8) * B)
    let E24 : ℝ[X] := (D12 + C (z 9) * X + C (z 10) * a + C (z 11) * B + C (z 12) * C8) *
      (D12 + C (z 13) * X + C (z 14) * a + C (z 15) * B + C (z 16) * C8)
    let F32 : ℝ[X] := (C8 + C (z 17) * X + C (z 18) * a + C (z 19) * B) *
      (E24 + C (z 20) * X + C (z 21) * a + C (z 22) * B + C (z 23) * C8 + C (z 24) * D12)
    have iden : normPolyBasis25 .product24 z = rows a B C8 D12 E24 F32 := rfl
    change statement (normPolyBasis25 .product24 z)
    rw [iden]
    exact law a B C8 D12 E24
  let w := cHalfNorm u v k a b τ
  change normPolyBasis25 .product24 w 7 = _
  rw [top]
  have hX : normX .product24 w=normX .product24 u := cHalfNorm_first6 u v k a b τ 1 (by decide)
  have hS : normS .product24 w=normS .product24 u := cHalfNorm_first6 u v k a b τ 2 (by decide)
  have hQ : normQ .product24 w=normQ .product24 u := cHalfNorm_first6 u v k a b τ 3 (by decide)
  have hH : normH .product24 w=normH .product24 u := cHalfNorm_first6 u v k a b τ 4 (by decide)
  have hT : normT .product24 w=normT .product24 u := cHalfNorm_first6 u v k a b τ 5 (by decide)
  rw [hX,hS,hQ,hH,hT]
  rw [show w 17=b 0 from rfl]
  rw [show w 18=b 1 from rfl]
  rw [show w 19=b 2 from rfl]
  rw [show w 20=a 0 from rfl]
  rw [show w 21=a 1+(Real.sqrt τ)⁻¹^2 from rfl]
  rw [show w 22=a 2 from rfl]
  rw [show w 23=a 3 from rfl]
  rw [show w 24=a 4 from rfl]
  have hp : normPolyBasis25 .product24 w 6=cHalfP u v k τ-C ((Real.sqrt τ)⁻¹^2)*normS .product24 u :=
    eq_sub_of_add_eq (cHalfP_mod_actual u v k a b hτ).symm
  rw [hp]
  unfold cHalfZ cLow12 normLower3
  simp only [map_add]; ring

/-- Positive bounded C edge realizes actual C: the removed divergent degree-two
component of the fifth vector is compensated by the actual sixth lower shift. -/
theorem cHalfProj_positive_actual (u:Fin 25→ℝ) (v k:Fin 4→ℝ) (a:Fin 5→ℝ) (b:Fin 3→ℝ) {τ:ℝ}
    (hτ:0<τ) : cHalfProj u v k a b τ∈ActualSpacesC := by
  let w := cHalfNorm u v k a b τ
  let P := cHalfProj u v k a b τ
  let G := cHalfG u v k a b τ
  let F := normBasis25 .product24 w
  have hG : ∀ i:Fin 8,i.val<6 → F i=G i := by
    intro i hi
    have hi6:i≠6 := by intro h; subst i; omega
    have hi7:i≠7 := by intro h; subst i; omega
    change polyToE32 (normPolyBasis25 .product24 w i)=cHalfG u v k a b τ i
    simp only [cHalfG,hi6,hi7,ite_false]
    rw [cHalfNorm_first6 u v k a b τ i hi]; rfl
  have hlast : F 7=G 7 := by
    change polyToE32 (normPolyBasis25 .product24 w 7)=cHalfG u v k a b τ 7
    simp only [cHalfG,eq_self,ite_true]
    rw [cHalfNorm_last u v k a b hτ]
    -- the two distinct literal pivots
    rfl
  have hfifth : G 6=F 6+((Real.sqrt τ)⁻¹^2) • F 2 := by
    change cHalfG u v k a b τ 6=_
    simp only [cHalfG,eq_self,ite_true]
    rw [cHalfP_mod_actual u v k a b hτ,map_add,←poly_smul,map_smul]
    have he : normPolyBasis25 .product24 w 2 = normS .product24 u :=
      cHalfNorm_first6 u v k a b τ 2 (by decide)
    rw [←he]
    rfl
  have project (P : Mat33) (F G : Fin 8 → E32) (z : ℝ)
      (hP : P ∈ Gr8) (hsp : subspaceOfProj P = Submodule.span ℝ (Set.range G))
      (hlin : LinearIndependent ℝ F) (hpre : ∀ i : Fin 8, i.val < 6 → F i = G i)
      (hend : F 7 = G 7) (hstep : G 6 = F 6 + z • F 2) :
      P = projOfFrame (gramSchmidt8 F) := by
    have hfix : ∀ i : Fin 8, matVec33 P (F i) = F i := by
      intro i
      rw [←mem_subspaceOfProj_iff,hsp]
      have inc (j : Fin 8) : G j ∈ Submodule.span ℝ (Set.range G) :=
        Submodule.subset_span ⟨j,rfl⟩
      by_cases h : i = 6
      · subst i
        rw [show F 6 = G 6 - z • G 2 by
          rw [hstep,←hpre 2 (by decide),add_sub_cancel_right]]
        exact Submodule.sub_mem _ (inc _) (Submodule.smul_mem _ _ (inc _))
      by_cases h' : i = 7
      · subst i
        rw [hend]
        exact inc _
      have hb : i.val ≠ 7 := fun hi => h' (Fin.ext hi)
      have ha : i.val ≠ 6 := fun hi => h (Fin.ext hi)
      rw [hpre i (by omega)]
      exact inc i
    exact (eq_projOfFrame_gramSchmidt8_of_fixes hP hlin hfix).2
  have hs := cHalfProj_span u v k a b τ
  have hp : P = normProj25 .product24 w :=
    project P F G ((Real.sqrt τ)⁻¹^2) hs.1 hs.2
      (linearIndependent_normBasis25 .product24 w) hG hlast hfifth
  exact Eq.mpr (congrArg (fun Q => Q ∈ ActualSpacesC) hp) (cNormProj_actual w)

theorem cHalfProj_boundary_mem_OmegaC (u:Fin 25→ℝ) (v k:Fin 4→ℝ) (a:Fin 5→ℝ) (b:Fin 3→ℝ) :
    cHalfProj u v k a b 0∈OmegaC := by
  have ht : (0:ℝ)∈closure (Set.Ioi 0) := by rw [closure_Ioi]; exact le_rfl
  have hi : Set.MapsTo (cHalfProj u v k a b) (Set.Ioi 0) ActualSpacesC :=
    fun τ hτ=>cHalfProj_positive_actual u v k a b hτ
  exact closure_mono hi.image_subset (image_closure_subset_closure_image (continuous_cHalfProj u v k a b) ⟨0,ht,rfl⟩)

#print axioms cHalfProj_positive_actual
#print axioms cHalfProj_boundary_mem_OmegaC
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart1
