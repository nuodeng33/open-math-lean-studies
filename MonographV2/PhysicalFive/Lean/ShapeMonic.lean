import ShapeJet
set_option autoImplicit false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option maxHeartbeats 2500000
namespace StructureCompetition.Physical45.CompensationRoots.PureShape
noncomputable section
def Gpoly (a b c d e t:ℝ):ℝ:=t^5+a*t^4+b*t^3+c*t^2+d*t+e
def Fpoly (x:Shape)(t:ℝ):ℝ:=F0 x*t^0+F1 x*t^1+F2 x*t^2+F3 x*t^3+F4 x*t^4+F5 x*t^5+F6 x*t^6
def G4 (a b c d e:ℝ):ℝ:= -a^7+6*a^5*b-5*a^4*c-10*a^3*b^2+4*a^3*d+12*a^2*b*c-3*a^2*e+4*a*b^3-6*a*b*d-3*a*c^2-3*b^2*c+2*b*e+2*c*d
theorem matching_constant (x:Shape):constant x= -G4 (x 0) (x 1) (x 2) (x 3) 0/(2*x 1-3*x 0*x 0):=by
 unfold constant G4
 simp only [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31, v32, v33, v34, v35, v36, v37, v38, v39, v40, v41, v42, v43, v44, v45, v46, v47, v48, v49, v50, v51, v52, v53, v54, v55, v56, v57, v58, v59, v60, v61, v62, v63, v64, v65, v66, v67, v68, v69, v70, v71, v72, v73, v74, v75, v76, v77, v78, v79, v80, v81, v82, v83, v84, v85, v86, v87, v88, v89, v90, v91, v92, v93, v94, v95, v96, v97, v98, v99, v100, v101, v102, v103, v104, v105, v106, v107, v108, v109, v110, v111, v112, v113, v114, v115, v116, v117, v118, v119, v120, v121, v122, v123, v124, v125, v126, v127, v128, v129, v130, v131, v132, v133, v134, v135, v136, v137, v138, v139,div_eq_mul_inv]
 ring
theorem constant_unique (a b c d e:ℝ) (hn:2*b-3*a*a≠0) : G4 a b c d e=0 ↔ e= -G4 a b c d 0/(2*b-3*a*a):=by
 rw [eq_div_iff hn];unfold G4;constructor <;> intro h <;> linear_combination h
end
end StructureCompetition.Physical45.CompensationRoots.PureShape
