import SevenPhysicalRecovery
open Polynomial MultiplicationBudget Set
namespace ChapterSixVolume
noncomputable section

/-- Actual seven-gate program with the original H,T0 prefix,
two signed products and final single product. Prior span corrections are
free. The final target residual is precisely the remaining E readout. -/
theorem seven_physical_recovery (T c u tau rho h v w d e b j k kap p : ℝ)
    (M N R K fcor gcor outcor target : P)
    (hu : (C u*X:P)^2=tau•evenGenerator T c+rho•(1:P))
    (hg : g7 h v w d e≠0) (hk : 0<kap)
    (hmem : let Z:=evenGenerator T c
            let U:=C u*X
            let V:=extend (extend (freeSpan Z U) (H7 Z U h v w)) (T7 Z U h v w d e b j k)
            M∈V ∧ N∈V ∧ R∈V ∧ K∈V ∧ fcor∈V ∧ gcor∈V ∧ outcor∈V)
    (hout : target=(sevenA M N R K kap+p•sevenB M N R K+fcor)*
        (sevenB M N R K+gcor)+outcor) :
    Computes (inputs ℝ) 7 target := by
  let Z := evenGenerator T c
  let U : P := C u*X
  let H := H7 Z U h v w
  let T0 := T7 Z U h v w d e b j k
  let E := freeSpan Z U
  let V := extend (extend E H) T0
  let V1 := extend (inputs ℝ) ((X:P)*X)
  let V2 := extend V1 (Z*Z)
  let C3 := H7left Z U h v w*H7right Z U h v w
  let V3 := extend V2 C3
  let lam := lam7 b j k tau h v w d e
  let b0 := b07 b tau v e d h
  let j0 := j07 j w d h v
  let Ho := Ho7 Z U h v w d e b0 j0 lam
  let L := Lpoly Z U d e
  let V4 := extend V3 (Ho*L)
  let r := Real.sqrt kap
  let V5 := extend V4 (sevenProd M N R K r)
  let V6 := extend V5 (sevenProd M N R K (-r))
  let A := sevenA M N R K kap
  let B := sevenB M N R K
  let F := A+p•B+fcor
  let G := B+gcor
  let V7 := extend V6 (F*G)
  have x0 : (X:P)∈inputs ℝ := Submodule.subset_span (by simp)
  have o0 : (1:P)∈inputs ℝ := Submodule.subset_span (by simp)
  have x1 : (X:P)∈V1 := extend_old x0
  have o1 : (1:P)∈V1 := extend_old o0
  have sq1 : (X:P)^2∈V1 := by rw [pow_two]; exact extend_new _ _
  have z1 : Z∈V1 := by
    change C T*((X:P)^2+C c)∈V1
    rw [←smul_eq_C_mul,show C c=c•(1:P) by simp [smul_eq_C_mul]]
    exact Submodule.smul_mem _ _ (Submodule.add_mem _ sq1 (Submodule.smul_mem _ _ o1))
  have u1 : U∈V1 := by
    change C u*(X:P)∈V1
    rw [←smul_eq_C_mul]
    exact Submodule.smul_mem _ _ x1
  have z2 : Z^2∈V2 := by rw [pow_two]; exact extend_new _ _
  have e2 : E≤V2 := by
    apply Submodule.span_le.mpr
    intro y hy
    simp only [mem_insert_iff,mem_singleton_iff] at hy
    rcases hy with rfl|rfl|rfl|rfl
    · exact extend_old o1
    · exact extend_old u1
    · exact extend_old z1
    · exact z2
  have hf3 : H7left Z U h v w∈V2 := by
    unfold H7left
    exact V2.add_mem (V2.add_mem z2 (V2.smul_mem _ (extend_old z1))) (V2.smul_mem _ (extend_old u1))
  have hg3 : H7right Z U h v w∈V2 := by
    unfold H7right
    exact V2.add_mem (V2.add_mem z2 (V2.smul_mem _ (extend_old z1))) (V2.smul_mem _ (extend_old u1))
  have huE : U^2∈E := by
    change U^2∈freeSpan Z U
    rw [show U^2=tau•Z+rho•(1:P) from hu]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (freeZ _ _)) (Submodule.smul_mem _ _ (free1 _ _))
  have H3 : H∈V3 := by
    have hp : C3∈V3 := extend_new _ _
    change H7left Z U h v w*H7right Z U h v w∈V3 at hp
    rw [H7_extra] at hp
    have h1 := V3.sub_mem hp (V3.smul_mem ((((h+1)/2)*v-w)*(w-((h-1)/2)*v)) (extend_old (e2 huE)))
    have h2 := V3.sub_mem h1 (V3.smul_mem (((h+1)/2)*((h-1)/2)) (extend_old z2))
    simpa only [add_sub_cancel_right] using h2
  have e3 : E≤V3 := e2.trans le_sup_left
  have hEH3 : extend E H≤V3 := sup_le e3 ((Submodule.span_singleton_le_iff_mem _ _).mpr H3)
  have hHo : Ho∈V3 := by
    change H+lam•Z^2+(b0+(h-d)*lam)•Z+(j0+(v-e)*lam)•U∈V3
    exact V3.add_mem (V3.add_mem (V3.add_mem H3 (V3.smul_mem _ (e3 (freeZ2 _ _))))
      (V3.smul_mem _ (e3 (freeZ _ _)))) (V3.smul_mem _ (e3 (freeU _ _)))
  have hL : L∈V3 := by
    change Z^2+d•Z+e•U∈V3
    exact V3.add_mem (V3.add_mem (e3 (freeZ2 _ _)) (V3.smul_mem _ (e3 (freeZ _ _))))
      (V3.smul_mem _ (e3 (freeU _ _)))
  have T4 : T0∈V4 := by
    have he : Ho*L-(T0+(d*h+lam)•H)∈E := T7_modulo Z U tau rho h v w d e b j k hu hg
    have hh := V4.sub_mem (extend_new V3 (Ho*L)) (extend_old (e3 he))
    have ht := V4.sub_mem hh (V4.smul_mem (d*h+lam) (extend_old H3))
    convert ht using 1
    abel
  have v4 : V≤V4 := sup_le (hEH3.trans le_sup_left) ((Submodule.span_singleton_le_iff_mem _ _).mpr T4)
  change M∈V ∧ N∈V ∧ R∈V ∧ K∈V ∧ fcor∈V ∧ gcor∈V ∧ outcor∈V at hmem
  rcases hmem with ⟨hM,hN,hR,hK,hf,hg',ho⟩
  have hplus1 : M+N+r•(R+K)∈V4 :=
    V4.add_mem (V4.add_mem (v4 hM) (v4 hN)) (V4.smul_mem _ (V4.add_mem (v4 hR) (v4 hK)))
  have hplus2 : M-N+r•(R-K)∈V4 :=
    V4.add_mem (V4.sub_mem (v4 hM) (v4 hN)) (V4.smul_mem _ (V4.sub_mem (v4 hR) (v4 hK)))
  have hminus1 : M+N+(-r)•(R+K)∈V5 :=
    extend_old (V4.add_mem (V4.add_mem (v4 hM) (v4 hN)) (V4.smul_mem _ (V4.add_mem (v4 hR) (v4 hK))))
  have hminus2 : M-N+(-r)•(R-K)∈V5 :=
    extend_old (V4.add_mem (V4.sub_mem (v4 hM) (v4 hN)) (V4.smul_mem _ (V4.sub_mem (v4 hR) (v4 hK))))
  have hp5 : sevenProd M N R K r∈V6 := extend_old (extend_new _ _)
  have hm6 : sevenProd M N R K (-r)∈V6 := extend_new _ _
  have hAB := sevenProd_readout M N R K kap hk V6 hp5 hm6
  have hF : F∈V6 := V6.add_mem (V6.add_mem hAB.1 (V6.smul_mem _ hAB.2))
    (extend_old (extend_old (v4 hf)))
  have hG : G∈V6 := V6.add_mem hAB.2 (extend_old (extend_old (v4 hg')))
  have ht : target∈V7 := by
    rw [hout]
    exact V7.add_mem (extend_new _ _) (extend_old (extend_old (extend_old (v4 ho))))
  exact .gate x0 x0 (.gate z1 z1 (.gate hf3 hg3 (.gate hHo hL
    (.gate hplus1 hplus2 (.gate hminus1 hminus2 (.gate hF hG (.finish ht)))))))

#print axioms seven_physical_recovery
end
end ChapterSixVolume
