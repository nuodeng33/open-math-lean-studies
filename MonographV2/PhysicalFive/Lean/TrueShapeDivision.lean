import ShapeMonic
set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
namespace StructureCompetition.Physical45.CompensationRoots.PureShape
noncomputable section
def q6 (a b c d e:ℝ):ℝ:=1
def q5 (a b c d e:ℝ):ℝ:=-((q6 a b c d e)*a)
def q4 (a b c d e:ℝ):ℝ:=-((q5 a b c d e)*a+(q6 a b c d e)*b)
def q3 (a b c d e:ℝ):ℝ:=-((q4 a b c d e)*a+(q5 a b c d e)*b+(q6 a b c d e)*c)
def q2 (a b c d e:ℝ):ℝ:=-((q3 a b c d e)*a+(q4 a b c d e)*b+(q5 a b c d e)*c+(q6 a b c d e)*d)
def q1 (a b c d e:ℝ):ℝ:=-((q2 a b c d e)*a+(q3 a b c d e)*b+(q4 a b c d e)*c+(q5 a b c d e)*d+(q6 a b c d e)*e)
def q0 (a b c d e:ℝ):ℝ:=-((q1 a b c d e)*a+(q2 a b c d e)*b+(q3 a b c d e)*c+(q4 a b c d e)*d+(q5 a b c d e)*e)
def z0 (a b c d e:ℝ):ℝ:= -((q0 a b c d e)*e)
def z1 (a b c d e:ℝ):ℝ:= -((q0 a b c d e)*d+(q1 a b c d e)*e)
def z2 (a b c d e:ℝ):ℝ:= -((q0 a b c d e)*c+(q1 a b c d e)*d+(q2 a b c d e)*e)
def z3 (a b c d e:ℝ):ℝ:= -((q0 a b c d e)*b+(q1 a b c d e)*c+(q2 a b c d e)*d+(q3 a b c d e)*e)
def z4 (a b c d e:ℝ):ℝ:= -((q0 a b c d e)*a+(q1 a b c d e)*b+(q2 a b c d e)*c+(q3 a b c d e)*d+(q4 a b c d e)*e)
def Qpoly (a b c d e:ℝ)(t:ℝ):ℝ:=(q0 a b c d e)*t^0+(q1 a b c d e)*t^1+(q2 a b c d e)*t^2+(q3 a b c d e)*t^3+(q4 a b c d e)*t^4+(q5 a b c d e)*t^5+(q6 a b c d e)*t^6
theorem raw_euclid (a b c d e:ℝ)(t:ℝ):t^11=Qpoly a b c d e t*Gpoly a b c d e t+(z0 a b c d e)*t^0+(z1 a b c d e)*t^1+(z2 a b c d e)*t^2+(z3 a b c d e)*t^3+(z4 a b c d e)*t^4 :=by unfold Qpoly Gpoly; simp only [q0,q1,q2,q3,q4,q5,q6,z0,z1,z2,z3,z4];ring
theorem fourth_ident (a b c d e:ℝ):z4 a b c d e=G4 a b c d e:=by unfold G4;simp only [q0,q1,q2,q3,q4,q5,q6,z0,z1,z2,z3,z4];ring
theorem F0_formula (x:Shape):F0 x=q0 (x 0) (x 1) (x 2) (x 3) (constant x):=by
 simp only [F0,constant,v107,v106,v105,v104,v103,v102,v101,v100,v99,v98,v97,v54,v52,v50,v44,v43,v42,v41,v40,v39,v38,v37,v36,v35,v34,v33,v32,v31,v30,v29,v28,v27,v26,v25,v24,v23,v22,v21,v20,v19,v18,v17,v16,v15,v14,v13,v12,v11,v3,v2,v1,v0,q0,q1,q2,q3,q4,q5,q6,z0,z1,z2,z3,z4] <;> ring
theorem F1_formula (x:Shape):F1 x=q1 (x 0) (x 1) (x 2) (x 3) (constant x):=by
 simp only [F1,constant,v99,v98,v97,v44,v43,v42,v41,v40,v39,v38,v37,v36,v35,v34,v33,v32,v31,v30,v29,v28,v27,v26,v25,v24,v23,v22,v21,v20,v19,v18,v17,v16,v15,v14,v13,v12,v11,v3,v2,v1,v0,q0,q1,q2,q3,q4,q5,q6,z0,z1,z2,z3,z4] <;> ring
theorem F2_formula (x:Shape):F2 x=q2 (x 0) (x 1) (x 2) (x 3) (constant x):=by
 simp only [F2,constant,v36,v35,v34,v33,v32,v31,v30,v29,v28,v27,v26,v25,v24,v23,v22,v21,v20,v19,v18,v17,v16,v15,v14,v13,v12,v11,v3,v2,v1,v0,q0,q1,q2,q3,q4,q5,q6,z0,z1,z2,z3,z4] <;> ring
theorem F3_formula (x:Shape):F3 x=q3 (x 0) (x 1) (x 2) (x 3) (constant x):=by
 simp only [F3,constant,v27,v26,v25,v24,v23,v22,v21,v20,v19,v18,v17,v16,v15,v14,v13,v12,v11,v2,v1,v0,q0,q1,q2,q3,q4,q5,q6,z0,z1,z2,z3,z4] <;> ring
theorem F4_formula (x:Shape):F4 x=q4 (x 0) (x 1) (x 2) (x 3) (constant x):=by
 simp only [F4,constant,v20,v19,v18,v17,v16,v15,v14,v13,v12,v11,v1,v0,q0,q1,q2,q3,q4,q5,q6,z0,z1,z2,z3,z4] <;> ring
theorem F5_formula (x:Shape):F5 x=q5 (x 0) (x 1) (x 2) (x 3) (constant x):=by
 simp only [F5,constant,v15,v14,v13,v12,v11,v0,q0,q1,q2,q3,q4,q5,q6,z0,z1,z2,z3,z4] <;> ring
theorem F6_formula (x:Shape):F6 x=q6 (x 0) (x 1) (x 2) (x 3) (constant x):=by
 simp only [F6,constant,v12,q0,q1,q2,q3,q4,q5,q6,z0,z1,z2,z3,z4] <;> ring
theorem res0_formula (x:Shape):res0 x=z0 (x 0) (x 1) (x 2) (x 3) (constant x):=by
 simp only [res0,constant,v110,v109,v108,v107,v106,v105,v104,v103,v102,v101,v100,v99,v98,v97,v54,v52,v50,v44,v43,v42,v41,v40,v39,v38,v37,v36,v35,v34,v33,v32,v31,v30,v29,v28,v27,v26,v25,v24,v23,v22,v21,v20,v19,v18,v17,v16,v15,v14,v13,v12,v11,v3,v2,v1,v0,q0,q1,q2,q3,q4,q5,q6,z0,z1,z2,z3,z4] <;> ring
theorem res1_formula (x:Shape):res1 x=z1 (x 0) (x 1) (x 2) (x 3) (constant x):=by
 simp only [res1,constant,v115,v114,v113,v112,v111,v107,v106,v105,v104,v103,v102,v101,v100,v99,v98,v97,v54,v52,v50,v44,v43,v42,v41,v40,v39,v38,v37,v36,v35,v34,v33,v32,v31,v30,v29,v28,v27,v26,v25,v24,v23,v22,v21,v20,v19,v18,v17,v16,v15,v14,v13,v12,v11,v3,v2,v1,v0,q0,q1,q2,q3,q4,q5,q6,z0,z1,z2,z3,z4] <;> ring
theorem s_formula (x:Shape):s x=z2 (x 0) (x 1) (x 2) (x 3) (constant x):=by
 simp only [s,constant,v122,v121,v120,v119,v118,v117,v116,v107,v106,v105,v104,v103,v102,v101,v100,v99,v98,v97,v54,v52,v50,v44,v43,v42,v41,v40,v39,v38,v37,v36,v35,v34,v33,v32,v31,v30,v29,v28,v27,v26,v25,v24,v23,v22,v21,v20,v19,v18,v17,v16,v15,v14,v13,v12,v11,v3,v2,v1,v0,q0,q1,q2,q3,q4,q5,q6,z0,z1,z2,z3,z4] <;> ring
theorem r_formula (x:Shape):r x=z3 (x 0) (x 1) (x 2) (x 3) (constant x):=by
 simp only [r,constant,v130,v129,v128,v127,v126,v125,v124,v123,v107,v106,v105,v104,v103,v102,v101,v100,v99,v98,v97,v78,v54,v52,v50,v44,v43,v42,v41,v40,v39,v38,v37,v36,v35,v34,v33,v32,v31,v30,v29,v28,v27,v26,v25,v24,v23,v22,v21,v20,v19,v18,v17,v16,v15,v14,v13,v12,v11,v3,v2,v1,v0,q0,q1,q2,q3,q4,q5,q6,z0,z1,z2,z3,z4] <;> ring
theorem fourth_formula (x:Shape):fourth x=z4 (x 0) (x 1) (x 2) (x 3) (constant x):=by
 simp only [fourth,constant,v139,v138,v137,v136,v135,v134,v133,v132,v131,v107,v106,v105,v104,v103,v102,v101,v100,v99,v98,v97,v89,v87,v54,v52,v50,v44,v43,v42,v41,v40,v39,v38,v37,v36,v35,v34,v33,v32,v31,v30,v29,v28,v27,v26,v25,v24,v23,v22,v21,v20,v19,v18,v17,v16,v15,v14,v13,v12,v11,v3,v2,v1,v0,q0,q1,q2,q3,q4,q5,q6,z0,z1,z2,z3,z4] <;> ring
theorem true_shape_division (x:Shape) (h:2*x 1-3*x 0*x 0≠0) (t:ℝ):
 t^11=Fpoly x t*Gpoly (x 0) (x 1) (x 2) (x 3) (constant x) t+res0 x+res1 x*t+s x*t^2+r x*t^3:=by
 have e0 := (constant_unique (x 0) (x 1) (x 2) (x 3) (constant x) h).mpr (matching_constant x)
 have q := raw_euclid (x 0) (x 1) (x 2) (x 3) (constant x) t
 unfold Fpoly
 unfold Qpoly at q
 rw [fourth_ident,e0] at q
 simp only [F0_formula,F1_formula,F2_formula,F3_formula,F4_formula,F5_formula,F6_formula,res0_formula,res1_formula,s_formula,r_formula]
 simpa only [zero_mul,add_zero,pow_zero,pow_one,mul_one] using q
#print axioms true_shape_division
end
end StructureCompetition.Physical45.CompensationRoots.PureShape
