module
public import Ch4Geom.M025

-- Source DropUnion.AHalfSpaceMembership
section PhysicalPart1
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section

def aNcoeff (k:Fin 5→ℝ) (τ:ℝ) (i:Fin 5) : ℝ :=
    Real.sqrt τ*k i+if i=0 then (Real.sqrt τ)⁻¹ else 0

def aHalfNorm (u:Fin 25→ℝ) (v k:Fin 5→ℝ) (τ:ℝ) : Fin 25→ℝ :=
  ![u 0,u 1,u 2,u 3,u 4,u 5,u 6,u 7,u 8,u 9,u 10,u 11,u 12,u 13,u 14,
    v 0+aNcoeff k τ 0,v 1+aNcoeff k τ 1,v 2+aNcoeff k τ 2,v 3+aNcoeff k τ 3,v 4+aNcoeff k τ 4,
    v 0-aNcoeff k τ 0,v 1-aNcoeff k τ 1,v 2-aNcoeff k τ 2,v 3-aNcoeff k τ 3,v 4-aNcoeff k τ 4]

lemma aHalfNorm_first7 (u:Fin 25→ℝ) (v k:Fin 5→ℝ) (τ:ℝ) (i:Fin 8) (hi:i.val<7) :
    normPolyBasis25 .square16 (aHalfNorm u v k τ) i=normPolyBasis25 .square16 u i := by
  let rows (a b c d e f : ℝ[X]) (i : Fin 8) : ℝ[X] := match i.val with
    | 0 => 1 | 1 => X | 2 => a | 3 => b | 4 => c | 5 => d | 6 => e | _ => f
  let front (u : Fin 25 → ℝ) (f : ℝ[X]) :=
    let a : ℝ[X] := X * X
    let B : ℝ[X] := X ^ 4 + C (u 0) * X ^ 3
    let C8 : ℝ[X] := B * B + C (u 1) * (a * B) + C (u 2) * (X * B) + C (u 3) * X ^ 3
    let D12 : ℝ[X] := (B + C (u 4) * X + C (u 5) * a) *
      (C8 + C (u 6) * X + C (u 7) * a + C (u 8) * B)
    let E16 : ℝ[X] := (B + C (u 9) * X + C (u 10) * a) *
      (D12 + C (u 11) * X + C (u 12) * a + C (u 13) * B + C (u 14) * C8)
    rows a B C8 D12 E16 f
  have initial (a b c d e f g : ℝ[X]) : rows a b c d e f i = rows a b c d e g i := by
    fin_cases i <;> first | rfl | norm_num at hi
  have rep (u : Fin 25 → ℝ) : ∃ f, normPolyBasis25 .square16 u = front u f := by
    let a : ℝ[X] := X * X
    let B : ℝ[X] := X ^ 4 + C (u 0) * X ^ 3
    let C8 : ℝ[X] := B * B + C (u 1) * (a * B) + C (u 2) * (X * B) + C (u 3) * X ^ 3
    let D12 : ℝ[X] := (B + C (u 4) * X + C (u 5) * a) *
      (C8 + C (u 6) * X + C (u 7) * a + C (u 8) * B)
    let E16 : ℝ[X] := (B + C (u 9) * X + C (u 10) * a) *
      (D12 + C (u 11) * X + C (u 12) * a + C (u 13) * B + C (u 14) * C8)
    let F32 : ℝ[X] :=
      (E16 + C (u 15) * X + C (u 16) * a + C (u 17) * B + C (u 18) * C8 + C (u 19) * D12) *
      (E16 + C (u 20) * X + C (u 21) * a + C (u 22) * B + C (u 23) * C8 + C (u 24) * D12)
    exact ⟨F32,rfl⟩
  have agree (x y : Fin 25 → ℝ) (f : ℝ[X])
      (h0 : x 0=y 0) (h1 : x 1=y 1) (h2 : x 2=y 2)
      (h3 : x 3=y 3) (h4 : x 4=y 4) (h5 : x 5=y 5)
      (h6 : x 6=y 6) (h7 : x 7=y 7) (h8 : x 8=y 8)
      (h9 : x 9=y 9) (h10 : x 10=y 10) (h11 : x 11=y 11)
      (h12 : x 12=y 12) (h13 : x 13=y 13) (h14 : x 14=y 14) :
      front x f = front y f := by
    simp only [front,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14]
  let w := aHalfNorm u v k τ
  obtain ⟨f,hw⟩ := rep w
  obtain ⟨g,hu⟩ := rep u
  have hx := agree w u f rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have step : front u f i = front u g i := by
    unfold front
    exact initial _ _ _ _ _ _ g
  exact (congrFun (hw.trans hx) i).trans (step.trans (congrFun hu i).symm)

lemma aLowShift_add (u:Fin 25→ℝ) (v k:Fin 5→ℝ) :
    aLowShift u (v+k)=aLowShift u v+aLowShift u k := by
  unfold aLowShift
  simp only [Pi.add_apply,map_add]; ring

lemma aLowShift_sub (u:Fin 25→ℝ) (v k:Fin 5→ℝ) :
    aLowShift u (v-k)=aLowShift u v-aLowShift u k := by
  unfold aLowShift
  simp only [Pi.sub_apply,map_sub]; ring

lemma aLowShift_ncoeff (u:Fin 25→ℝ) (k:Fin 5→ℝ) (τ:ℝ) :
    aLowShift u (aNcoeff k τ)=C (Real.sqrt τ)*aLowShift u k+C ((Real.sqrt τ)⁻¹)*X := by
  unfold aLowShift aNcoeff
  simp only [map_add,map_mul,
    show (1:Fin 5)≠0 by decide,show (2:Fin 5)≠0 by decide,show (3:Fin 5)≠0 by decide,show (4:Fin 5)≠0 by decide,
    ite_true,ite_false,add_zero]
  rw [normX_eq]
  ring

lemma aHalfNorm_last (u:Fin 25→ℝ) (v k:Fin 5→ℝ) (τ:ℝ) :
    normPolyBasis25 .square16 (aHalfNorm u v k τ) 7 =
    (normPolyBasis25 .square16 u 6+aLowShift u (v+aNcoeff k τ))*
      (normPolyBasis25 .square16 u 6+aLowShift u (v-aNcoeff k τ)) := by
  have top (z : Fin 25 → ℝ) : normPolyBasis25 .square16 z 7 =
    (normPolyBasis25 .square16 z 6+
    C (z 15)*normX .square16 z+C (z 16)*normS .square16 z+C (z 17)*normQ .square16 z+
      C (z 18)*normH .square16 z+C (z 19)*normT .square16 z)*
    (normPolyBasis25 .square16 z 6+
    C (z 20)*normX .square16 z+C (z 21)*normS .square16 z+C (z 22)*normQ .square16 z+
      C (z 23)*normH .square16 z+C (z 24)*normT .square16 z) := by
    let rows (a b c d e f : ℝ[X]) (i : Fin 8) : ℝ[X] := match i.val with
      | 0 => 1 | 1 => X | 2 => a | 3 => b | 4 => c | 5 => d | 6 => e | _ => f
    let statement (r : Fin 8 → ℝ[X]) : Prop := r 7 =
      (r 6+
      C (z 15)*r 1+C (z 16)*r 2+C (z 17)*r 3+
        C (z 18)*r 4+C (z 19)*r 5)*
      (r 6+
      C (z 20)*r 1+C (z 21)*r 2+C (z 22)*r 3+
        C (z 23)*r 4+C (z 24)*r 5)
    have law (a B C8 D12 E16 : ℝ[X]) :
      let F32 : ℝ[X] :=
        (E16 + C (z 15) * X + C (z 16) * a + C (z 17) * B + C (z 18) * C8 + C (z 19) * D12) *
        (E16 + C (z 20) * X + C (z 21) * a + C (z 22) * B + C (z 23) * C8 + C (z 24) * D12)
      statement (rows a B C8 D12 E16 F32) := by
      rfl
    let a : ℝ[X] := X * X
    let B : ℝ[X] := X ^ 4 + C (z 0) * X ^ 3
    let C8 : ℝ[X] := B * B + C (z 1) * (a * B) + C (z 2) * (X * B) + C (z 3) * X ^ 3
    let D12 : ℝ[X] := (B + C (z 4) * X + C (z 5) * a) *
      (C8 + C (z 6) * X + C (z 7) * a + C (z 8) * B)
    let E16 : ℝ[X] := (B + C (z 9) * X + C (z 10) * a) *
      (D12 + C (z 11) * X + C (z 12) * a + C (z 13) * B + C (z 14) * C8)
    let F32 : ℝ[X] :=
      (E16 + C (z 15) * X + C (z 16) * a + C (z 17) * B + C (z 18) * C8 + C (z 19) * D12) *
      (E16 + C (z 20) * X + C (z 21) * a + C (z 22) * B + C (z 23) * C8 + C (z 24) * D12)
    have iden : normPolyBasis25 .square16 z = rows a B C8 D12 E16 F32 := rfl
    change statement (normPolyBasis25 .square16 z)
    rw [iden]
    exact law a B C8 D12 E16
  let w := aHalfNorm u v k τ
  change normPolyBasis25 .square16 w 7 = _
  rw [top]
  have h6 : normPolyBasis25 .square16 w 6=normPolyBasis25 .square16 u 6 :=
    aHalfNorm_first7 u v k τ 6 (by decide)
  have hX : normX .square16 w=normX .square16 u :=
    aHalfNorm_first7 u v k τ 1 (by decide)
  have hS : normS .square16 w=normS .square16 u :=
    aHalfNorm_first7 u v k τ 2 (by decide)
  have hQ : normQ .square16 w=normQ .square16 u :=
    aHalfNorm_first7 u v k τ 3 (by decide)
  have hH : normH .square16 w=normH .square16 u :=
    aHalfNorm_first7 u v k τ 4 (by decide)
  have hT : normT .square16 w=normT .square16 u :=
    aHalfNorm_first7 u v k τ 5 (by decide)
  rw [h6,hX,hS,hQ,hH,hT]
  rw [show w 15=v 0+aNcoeff k τ 0 from rfl]
  rw [show w 16=v 1+aNcoeff k τ 1 from rfl]
  rw [show w 17=v 2+aNcoeff k τ 2 from rfl]
  rw [show w 18=v 3+aNcoeff k τ 3 from rfl]
  rw [show w 19=v 4+aNcoeff k τ 4 from rfl]
  rw [show w 20=v 0-aNcoeff k τ 0 from rfl]
  rw [show w 21=v 1-aNcoeff k τ 1 from rfl]
  rw [show w 22=v 2-aNcoeff k τ 2 from rfl]
  rw [show w 23=v 3-aNcoeff k τ 3 from rfl]
  rw [show w 24=v 4-aNcoeff k τ 4 from rfl]
  unfold aLowShift
  simp only [Pi.add_apply,Pi.sub_apply,add_assoc]

lemma aHalfY_mod_actual (u:Fin 25→ℝ) (v k:Fin 5→ℝ) {τ:ℝ} (hτ:0<τ) :
    aHalfY u v k τ=normPolyBasis25 .square16 (aHalfNorm u v k τ) 7+
      C ((Real.sqrt τ)⁻¹^2)*normS .square16 u := by
  rw [aHalfNorm_last,aLowShift_add,aLowShift_sub,aLowShift_ncoeff,normS_eq]
  unfold aHalfY
  have hq : (Real.sqrt τ)^2=τ := Real.sq_sqrt hτ.le
  have hp : Real.sqrt τ*(Real.sqrt τ)⁻¹=1 := mul_inv_cancel₀ (Real.sqrt_pos.2 hτ).ne'
  calc
    _ = (normPolyBasis25 .square16 u 6+aLowShift u v)^2-
      C 2*(X*aLowShift u k)-C ((Real.sqrt τ)^2)*(aLowShift u k)^2 := by rw [hq]
    _ = _ := by
      have hcross : C (Real.sqrt τ)*C ((Real.sqrt τ)⁻¹)=1 := by rw [←map_mul,hp,map_one]
      rw [map_pow,map_pow]
      -- Expand only the square; factor the mixed coefficient before reducing it.
      have hh : (C (Real.sqrt τ)*aLowShift u k+C ((Real.sqrt τ)⁻¹)*X)^2=
          C (Real.sqrt τ)^2*(aLowShift u k)^2+
            (2:ℝ[X])*(C (Real.sqrt τ)*C ((Real.sqrt τ)⁻¹))*(X*aLowShift u k)+
            C ((Real.sqrt τ)⁻¹)^2*(X*X) := by ring
      rw [show (normPolyBasis25 .square16 u 6+(aLowShift u v+
            (C (Real.sqrt τ)*aLowShift u k+C ((Real.sqrt τ)⁻¹)*X)))*
          (normPolyBasis25 .square16 u 6+(aLowShift u v-
            (C (Real.sqrt τ)*aLowShift u k+C ((Real.sqrt τ)⁻¹)*X))) =
          (normPolyBasis25 .square16 u 6+aLowShift u v)^2-(C (Real.sqrt τ)*aLowShift u k+
            C ((Real.sqrt τ)⁻¹)*X)^2 by ring,hh,hcross,mul_one,map_ofNat]
      ring

/-- Every positive point of the original bounded half-space curve is a true actual A
last space. The discarded divergent square is exactly the existing degree-two prefix. -/
theorem aHalfProj_positive_actual (u:Fin 25→ℝ) (v k:Fin 5→ℝ) {τ:ℝ} (hτ:0<τ) :
    aHalfProj u v k τ∈ActualSpacesA := by
  let w := aHalfNorm u v k τ
  let P := aHalfProj u v k τ
  let G := aHalfG u v k τ
  let F := normBasis25 .square16 w
  have hG : ∀ i:Fin 8,i.val<7 → F i=G i := by
    intro i hi
    have hne:i≠7 := by intro h;subst i;omega
    change polyToE32 (normPolyBasis25 .square16 w i)=aHalfG u v k τ i
    simp only [aHalfG,hne,ite_false]
    rw [aHalfNorm_first7 u v k τ i hi]
    rfl
  have hlast : G 7=F 7+((Real.sqrt τ)⁻¹^2) • F 2 := by
    change aHalfG u v k τ 7=_
    simp only [aHalfG,eq_self,ite_true]
    rw [aHalfY_mod_actual u v k hτ,map_add,←poly_smul,map_smul]
    have he : normPolyBasis25 .square16 w 2 = normS .square16 u :=
      aHalfNorm_first7 u v k τ 2 (by decide)
    rw [←he]
    rfl
  have project (P : Mat33) (F G : Fin 8 → E32) (z : ℝ)
      (hP : P ∈ Gr8) (hsp : subspaceOfProj P = Submodule.span ℝ (Set.range G))
      (hlin : LinearIndependent ℝ F) (hpre : ∀ i : Fin 8, i.val < 7 → F i = G i)
      (hstep : G 7 = F 7 + z • F 2) :
      P = projOfFrame (gramSchmidt8 F) := by
    have hfix : ∀ i : Fin 8, matVec33 P (F i) = F i := by
      intro i
      rw [←mem_subspaceOfProj_iff,hsp]
      have inc (j : Fin 8) : G j ∈ Submodule.span ℝ (Set.range G) :=
        Submodule.subset_span ⟨j,rfl⟩
      by_cases h : i = 7
      · subst i
        rw [show F 7 = G 7 - z • G 2 by
          rw [hstep,←hpre 2 (by decide),add_sub_cancel_right]]
        exact Submodule.sub_mem _ (inc _) (Submodule.smul_mem _ _ (inc _))
      have ha : i.val ≠ 7 := fun hi => h (Fin.ext hi)
      rw [hpre i (by omega)]
      exact inc i
    exact (eq_projOfFrame_gramSchmidt8_of_fixes hP hlin hfix).2
  have hs := aHalfProj_span u v k τ
  have hp : P = normProj25 .square16 w :=
    project P F G ((Real.sqrt τ)⁻¹^2) hs.1 hs.2
      (linearIndependent_normBasis25 .square16 w) hG hlast
  exact Eq.mpr (congrArg (fun Q => Q ∈ ActualSpacesA) hp) (aNormProj_actual w)

/-- The zero-parameter boundary is in the actual A compactification by continuous
positive realization; no premise that the boundary belonged to the actual closure. -/
theorem aHalfProj_boundary_mem_OmegaA (u:Fin 25→ℝ) (v k:Fin 5→ℝ) :
    aHalfProj u v k 0∈OmegaA := by
  have ht : (0:ℝ)∈closure (Set.Ioi 0) := by rw [closure_Ioi]; exact le_rfl
  have hi : Set.MapsTo (aHalfProj u v k) (Set.Ioi 0) ActualSpacesA :=
    fun τ hτ=>aHalfProj_positive_actual u v k hτ
  exact closure_mono hi.image_subset (image_closure_subset_closure_image (continuous_aHalfProj u v k) ⟨0,ht,rfl⟩)

#print axioms aHalfProj_positive_actual
#print axioms aHalfProj_boundary_mem_OmegaA
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart1
