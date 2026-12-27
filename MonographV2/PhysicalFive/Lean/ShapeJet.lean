import Mathlib.Tactic
set_option autoImplicit false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace StructureCompetition.Physical45.CompensationRoots.PureShape
noncomputable section
abbrev Shape:=Fin 4→ℝ
def base:Shape:= ![-1,1,0,-1]
def ray (u:Shape) (t:ℝ):Shape:=fun i=>base i+t*u i
@[simp] theorem ray0 (u:Shape):ray u 0=base:=by funext i;simp [ray]
def v0 (x:Shape):ℝ:=x 0
private theorem e0:v0 base=-1:=by norm_num [v0,base,Matrix.cons_val_zero,Matrix.cons_val_succ]
private theorem d0 (u:Shape):HasDerivAt (fun t=>v0 (ray u t)) ((1)*(u 0)) 0:=by simpa [v0,ray] using ((hasDerivAt_id' (0:ℝ)).mul_const (u 0)).const_add (base 0)
def v1 (x:Shape):ℝ:=x 1
private theorem e1:v1 base=1:=by norm_num [v1,base,Matrix.cons_val_zero,Matrix.cons_val_succ]
private theorem d1 (u:Shape):HasDerivAt (fun t=>v1 (ray u t)) ((1)*(u 1)) 0:=by simpa [v1,ray] using ((hasDerivAt_id' (0:ℝ)).mul_const (u 1)).const_add (base 1)
def v2 (x:Shape):ℝ:=x 2
private theorem e2:v2 base=0:=by norm_num [v2,base,Matrix.cons_val_zero,Matrix.cons_val_succ]
private theorem d2 (u:Shape):HasDerivAt (fun t=>v2 (ray u t)) ((1)*(u 2)) 0:=by simpa [v2,ray] using ((hasDerivAt_id' (0:ℝ)).mul_const (u 2)).const_add (base 2)
def v3 (x:Shape):ℝ:=x 3
private theorem e3:v3 base=-1:=by norm_num [v3,base,Matrix.cons_val_zero,Matrix.cons_val_succ]
private theorem d3 (u:Shape):HasDerivAt (fun t=>v3 (ray u t)) ((1)*(u 3)) 0:=by simpa [v3,ray] using ((hasDerivAt_id' (0:ℝ)).mul_const (u 3)).const_add (base 3)
def v4 (_:Shape):ℝ:=2
private theorem e4:v4 base=2:=rfl
private theorem d4 (u:Shape):HasDerivAt (fun t=>v4 (ray u t)) (0) 0:=by exact hasDerivAt_const (0:ℝ) (2:ℝ)
def v5 (x:Shape):ℝ:=v1 x * v4 x
private theorem e5:v5 base=2:=by norm_num [v5,e1, e4]
private theorem d5 (u:Shape):HasDerivAt (fun t=>v5 (ray u t)) ((2)*(u 1)) 0:=by
 have H:=(d1 u).mul (d4 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e1, e4]
 all_goals try norm_num
 all_goals ring
def v6 (_:Shape):ℝ:=3
private theorem e6:v6 base=3:=rfl
private theorem d6 (u:Shape):HasDerivAt (fun t=>v6 (ray u t)) (0) 0:=by exact hasDerivAt_const (0:ℝ) (3:ℝ)
def v7 (x:Shape):ℝ:=v0 x * v6 x
private theorem e7:v7 base=-3:=by norm_num [v7,e0, e6]
private theorem d7 (u:Shape):HasDerivAt (fun t=>v7 (ray u t)) ((3)*(u 0)) 0:=by
 have H:=(d0 u).mul (d6 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e0, e6]
 all_goals try norm_num
 all_goals ring
def v8 (x:Shape):ℝ:=v7 x * v0 x
private theorem e8:v8 base=3:=by norm_num [v8,e7, e0]
private theorem d8 (u:Shape):HasDerivAt (fun t=>v8 (ray u t)) ((-6)*(u 0)) 0:=by
 have H:=(d7 u).mul (d0 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e7, e0]
 all_goals try norm_num
 all_goals ring
def v9 (x:Shape):ℝ:=-v8 x
private theorem e9:v9 base=-3:=by norm_num [v9,e8]
private theorem d9 (u:Shape):HasDerivAt (fun t=>v9 (ray u t)) ((6)*(u 0)) 0:=by
 have H:=(d8 u).neg
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e8]
 all_goals try norm_num
 all_goals ring
def v10 (x:Shape):ℝ:=v5 x + v9 x
private theorem e10:v10 base=-1:=by norm_num [v10,e5, e9]
private theorem d10 (u:Shape):HasDerivAt (fun t=>v10 (ray u t)) ((6)*(u 0) + (2)*(u 1)) 0:=by
 have H:=(d5 u).add (d9 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e5, e9]
 all_goals try norm_num
 all_goals ring
def v11 (_:Shape):ℝ:=0
private theorem e11:v11 base=0:=rfl
private theorem d11 (u:Shape):HasDerivAt (fun t=>v11 (ray u t)) (0) 0:=by exact hasDerivAt_const (0:ℝ) (0:ℝ)
def v12 (_:Shape):ℝ:=1
private theorem e12:v12 base=1:=rfl
private theorem d12 (u:Shape):HasDerivAt (fun t=>v12 (ray u t)) (0) 0:=by exact hasDerivAt_const (0:ℝ) (1:ℝ)
def v13 (x:Shape):ℝ:=v12 x * v0 x
private theorem e13:v13 base=-1:=by norm_num [v13,e12, e0]
private theorem d13 (u:Shape):HasDerivAt (fun t=>v13 (ray u t)) ((1)*(u 0)) 0:=by
 have H:=(d12 u).mul (d0 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e12, e0]
 all_goals try norm_num
 all_goals ring
def v14 (x:Shape):ℝ:=v11 x + v13 x
private theorem e14:v14 base=-1:=by norm_num [v14,e11, e13]
private theorem d14 (u:Shape):HasDerivAt (fun t=>v14 (ray u t)) ((1)*(u 0)) 0:=by
 have H:=(d11 u).add (d13 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e11, e13]
 all_goals try norm_num
 all_goals ring
def v15 (x:Shape):ℝ:=-v14 x
private theorem e15:v15 base=1:=by norm_num [v15,e14]
private theorem d15 (u:Shape):HasDerivAt (fun t=>v15 (ray u t)) ((-1)*(u 0)) 0:=by
 have H:=(d14 u).neg
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e14]
 all_goals try norm_num
 all_goals ring
def v16 (x:Shape):ℝ:=v15 x * v0 x
private theorem e16:v16 base=-1:=by norm_num [v16,e15, e0]
private theorem d16 (u:Shape):HasDerivAt (fun t=>v16 (ray u t)) ((2)*(u 0)) 0:=by
 have H:=(d15 u).mul (d0 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e15, e0]
 all_goals try norm_num
 all_goals ring
def v17 (x:Shape):ℝ:=v11 x + v16 x
private theorem e17:v17 base=-1:=by norm_num [v17,e11, e16]
private theorem d17 (u:Shape):HasDerivAt (fun t=>v17 (ray u t)) ((2)*(u 0)) 0:=by
 have H:=(d11 u).add (d16 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e11, e16]
 all_goals try norm_num
 all_goals ring
def v18 (x:Shape):ℝ:=v12 x * v1 x
private theorem e18:v18 base=1:=by norm_num [v18,e12, e1]
private theorem d18 (u:Shape):HasDerivAt (fun t=>v18 (ray u t)) ((1)*(u 1)) 0:=by
 have H:=(d12 u).mul (d1 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e12, e1]
 all_goals try norm_num
 all_goals ring
def v19 (x:Shape):ℝ:=v17 x + v18 x
private theorem e19:v19 base=0:=by norm_num [v19,e17, e18]
private theorem d19 (u:Shape):HasDerivAt (fun t=>v19 (ray u t)) ((2)*(u 0) + (1)*(u 1)) 0:=by
 have H:=(d17 u).add (d18 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e17, e18]
 all_goals try norm_num
 all_goals ring
def v20 (x:Shape):ℝ:=-v19 x
private theorem e20:v20 base=0:=by norm_num [v20,e19]
private theorem d20 (u:Shape):HasDerivAt (fun t=>v20 (ray u t)) ((-2)*(u 0) + (-1)*(u 1)) 0:=by
 have H:=(d19 u).neg
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e19]
 all_goals try norm_num
 all_goals ring
def v21 (x:Shape):ℝ:=v20 x * v0 x
private theorem e21:v21 base=0:=by norm_num [v21,e20, e0]
private theorem d21 (u:Shape):HasDerivAt (fun t=>v21 (ray u t)) ((2)*(u 0) + (1)*(u 1)) 0:=by
 have H:=(d20 u).mul (d0 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e20, e0]
 all_goals try norm_num
 all_goals ring
def v22 (x:Shape):ℝ:=v11 x + v21 x
private theorem e22:v22 base=0:=by norm_num [v22,e11, e21]
private theorem d22 (u:Shape):HasDerivAt (fun t=>v22 (ray u t)) ((2)*(u 0) + (1)*(u 1)) 0:=by
 have H:=(d11 u).add (d21 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e11, e21]
 all_goals try norm_num
 all_goals ring
def v23 (x:Shape):ℝ:=v15 x * v1 x
private theorem e23:v23 base=1:=by norm_num [v23,e15, e1]
private theorem d23 (u:Shape):HasDerivAt (fun t=>v23 (ray u t)) ((-1)*(u 0) + (1)*(u 1)) 0:=by
 have H:=(d15 u).mul (d1 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e15, e1]
 all_goals try norm_num
 all_goals ring
def v24 (x:Shape):ℝ:=v22 x + v23 x
private theorem e24:v24 base=1:=by norm_num [v24,e22, e23]
private theorem d24 (u:Shape):HasDerivAt (fun t=>v24 (ray u t)) ((1)*(u 0) + (2)*(u 1)) 0:=by
 have H:=(d22 u).add (d23 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e22, e23]
 all_goals try norm_num
 all_goals ring
def v25 (x:Shape):ℝ:=v12 x * v2 x
private theorem e25:v25 base=0:=by norm_num [v25,e12, e2]
private theorem d25 (u:Shape):HasDerivAt (fun t=>v25 (ray u t)) ((1)*(u 2)) 0:=by
 have H:=(d12 u).mul (d2 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e12, e2]
 all_goals try norm_num
 all_goals ring
def v26 (x:Shape):ℝ:=v24 x + v25 x
private theorem e26:v26 base=1:=by norm_num [v26,e24, e25]
private theorem d26 (u:Shape):HasDerivAt (fun t=>v26 (ray u t)) ((1)*(u 0) + (2)*(u 1) + (1)*(u 2)) 0:=by
 have H:=(d24 u).add (d25 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e24, e25]
 all_goals try norm_num
 all_goals ring
def v27 (x:Shape):ℝ:=-v26 x
private theorem e27:v27 base=-1:=by norm_num [v27,e26]
private theorem d27 (u:Shape):HasDerivAt (fun t=>v27 (ray u t)) ((-1)*(u 0) + (-2)*(u 1) + (-1)*(u 2)) 0:=by
 have H:=(d26 u).neg
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e26]
 all_goals try norm_num
 all_goals ring
def v28 (x:Shape):ℝ:=v27 x * v0 x
private theorem e28:v28 base=1:=by norm_num [v28,e27, e0]
private theorem d28 (u:Shape):HasDerivAt (fun t=>v28 (ray u t)) ((2)*(u 1) + (1)*(u 2)) 0:=by
 have H:=(d27 u).mul (d0 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e27, e0]
 all_goals try norm_num
 all_goals ring
def v29 (x:Shape):ℝ:=v11 x + v28 x
private theorem e29:v29 base=1:=by norm_num [v29,e11, e28]
private theorem d29 (u:Shape):HasDerivAt (fun t=>v29 (ray u t)) ((2)*(u 1) + (1)*(u 2)) 0:=by
 have H:=(d11 u).add (d28 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e11, e28]
 all_goals try norm_num
 all_goals ring
def v30 (x:Shape):ℝ:=v20 x * v1 x
private theorem e30:v30 base=0:=by norm_num [v30,e20, e1]
private theorem d30 (u:Shape):HasDerivAt (fun t=>v30 (ray u t)) ((-2)*(u 0) + (-1)*(u 1)) 0:=by
 have H:=(d20 u).mul (d1 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e20, e1]
 all_goals try norm_num
 all_goals ring
def v31 (x:Shape):ℝ:=v29 x + v30 x
private theorem e31:v31 base=1:=by norm_num [v31,e29, e30]
private theorem d31 (u:Shape):HasDerivAt (fun t=>v31 (ray u t)) ((-2)*(u 0) + (1)*(u 1) + (1)*(u 2)) 0:=by
 have H:=(d29 u).add (d30 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e29, e30]
 all_goals try norm_num
 all_goals ring
def v32 (x:Shape):ℝ:=v15 x * v2 x
private theorem e32:v32 base=0:=by norm_num [v32,e15, e2]
private theorem d32 (u:Shape):HasDerivAt (fun t=>v32 (ray u t)) ((1)*(u 2)) 0:=by
 have H:=(d15 u).mul (d2 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e15, e2]
 all_goals try norm_num
 all_goals ring
def v33 (x:Shape):ℝ:=v31 x + v32 x
private theorem e33:v33 base=1:=by norm_num [v33,e31, e32]
private theorem d33 (u:Shape):HasDerivAt (fun t=>v33 (ray u t)) ((-2)*(u 0) + (1)*(u 1) + (2)*(u 2)) 0:=by
 have H:=(d31 u).add (d32 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e31, e32]
 all_goals try norm_num
 all_goals ring
def v34 (x:Shape):ℝ:=v12 x * v3 x
private theorem e34:v34 base=-1:=by norm_num [v34,e12, e3]
private theorem d34 (u:Shape):HasDerivAt (fun t=>v34 (ray u t)) ((1)*(u 3)) 0:=by
 have H:=(d12 u).mul (d3 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e12, e3]
 all_goals try norm_num
 all_goals ring
def v35 (x:Shape):ℝ:=v33 x + v34 x
private theorem e35:v35 base=0:=by norm_num [v35,e33, e34]
private theorem d35 (u:Shape):HasDerivAt (fun t=>v35 (ray u t)) ((-2)*(u 0) + (1)*(u 1) + (2)*(u 2) + (1)*(u 3)) 0:=by
 have H:=(d33 u).add (d34 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e33, e34]
 all_goals try norm_num
 all_goals ring
def v36 (x:Shape):ℝ:=-v35 x
private theorem e36:v36 base=0:=by norm_num [v36,e35]
private theorem d36 (u:Shape):HasDerivAt (fun t=>v36 (ray u t)) ((2)*(u 0) + (-1)*(u 1) + (-2)*(u 2) + (-1)*(u 3)) 0:=by
 have H:=(d35 u).neg
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e35]
 all_goals try norm_num
 all_goals ring
def v37 (x:Shape):ℝ:=v36 x * v0 x
private theorem e37:v37 base=0:=by norm_num [v37,e36, e0]
private theorem d37 (u:Shape):HasDerivAt (fun t=>v37 (ray u t)) ((-2)*(u 0) + (1)*(u 1) + (2)*(u 2) + (1)*(u 3)) 0:=by
 have H:=(d36 u).mul (d0 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e36, e0]
 all_goals try norm_num
 all_goals ring
def v38 (x:Shape):ℝ:=v11 x + v37 x
private theorem e38:v38 base=0:=by norm_num [v38,e11, e37]
private theorem d38 (u:Shape):HasDerivAt (fun t=>v38 (ray u t)) ((-2)*(u 0) + (1)*(u 1) + (2)*(u 2) + (1)*(u 3)) 0:=by
 have H:=(d11 u).add (d37 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e11, e37]
 all_goals try norm_num
 all_goals ring
def v39 (x:Shape):ℝ:=v27 x * v1 x
private theorem e39:v39 base=-1:=by norm_num [v39,e27, e1]
private theorem d39 (u:Shape):HasDerivAt (fun t=>v39 (ray u t)) ((-1)*(u 0) + (-3)*(u 1) + (-1)*(u 2)) 0:=by
 have H:=(d27 u).mul (d1 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e27, e1]
 all_goals try norm_num
 all_goals ring
def v40 (x:Shape):ℝ:=v38 x + v39 x
private theorem e40:v40 base=-1:=by norm_num [v40,e38, e39]
private theorem d40 (u:Shape):HasDerivAt (fun t=>v40 (ray u t)) ((-3)*(u 0) + (-2)*(u 1) + (1)*(u 2) + (1)*(u 3)) 0:=by
 have H:=(d38 u).add (d39 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e38, e39]
 all_goals try norm_num
 all_goals ring
def v41 (x:Shape):ℝ:=v20 x * v2 x
private theorem e41:v41 base=0:=by norm_num [v41,e20, e2]
private theorem d41 (u:Shape):HasDerivAt (fun t=>v41 (ray u t)) (0) 0:=by
 have H:=(d20 u).mul (d2 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e20, e2]
 all_goals try norm_num
 all_goals ring
def v42 (x:Shape):ℝ:=v40 x + v41 x
private theorem e42:v42 base=-1:=by norm_num [v42,e40, e41]
private theorem d42 (u:Shape):HasDerivAt (fun t=>v42 (ray u t)) ((-3)*(u 0) + (-2)*(u 1) + (1)*(u 2) + (1)*(u 3)) 0:=by
 have H:=(d40 u).add (d41 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e40, e41]
 all_goals try norm_num
 all_goals ring
def v43 (x:Shape):ℝ:=v15 x * v3 x
private theorem e43:v43 base=-1:=by norm_num [v43,e15, e3]
private theorem d43 (u:Shape):HasDerivAt (fun t=>v43 (ray u t)) ((1)*(u 0) + (1)*(u 3)) 0:=by
 have H:=(d15 u).mul (d3 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e15, e3]
 all_goals try norm_num
 all_goals ring
def v44 (x:Shape):ℝ:=v42 x + v43 x
private theorem e44:v44 base=-2:=by norm_num [v44,e42, e43]
private theorem d44 (u:Shape):HasDerivAt (fun t=>v44 (ray u t)) ((-2)*(u 0) + (-2)*(u 1) + (1)*(u 2) + (2)*(u 3)) 0:=by
 have H:=(d42 u).add (d43 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e42, e43]
 all_goals try norm_num
 all_goals ring
def v45 (x:Shape):ℝ:=v12 x * v11 x
private theorem e45:v45 base=0:=by norm_num [v45,e12, e11]
private theorem d45 (u:Shape):HasDerivAt (fun t=>v45 (ray u t)) (0) 0:=by
 have H:=(d12 u).mul (d11 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e12, e11]
 all_goals try norm_num
 all_goals ring
def v46 (x:Shape):ℝ:=v44 x + v45 x
private theorem e46:v46 base=-2:=by norm_num [v46,e44, e45]
private theorem d46 (u:Shape):HasDerivAt (fun t=>v46 (ray u t)) ((-2)*(u 0) + (-2)*(u 1) + (1)*(u 2) + (2)*(u 3)) 0:=by
 have H:=(d44 u).add (d45 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e44, e45]
 all_goals try norm_num
 all_goals ring
def v47 (x:Shape):ℝ:=-v46 x
private theorem e47:v47 base=2:=by norm_num [v47,e46]
private theorem d47 (u:Shape):HasDerivAt (fun t=>v47 (ray u t)) ((2)*(u 0) + (2)*(u 1) + (-1)*(u 2) + (-2)*(u 3)) 0:=by
 have H:=(d46 u).neg
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e46]
 all_goals try norm_num
 all_goals ring
def v48 (x:Shape):ℝ:=v47 x * v0 x
private theorem e48:v48 base=-2:=by norm_num [v48,e47, e0]
private theorem d48 (u:Shape):HasDerivAt (fun t=>v48 (ray u t)) ((-2)*(u 1) + (1)*(u 2) + (2)*(u 3)) 0:=by
 have H:=(d47 u).mul (d0 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e47, e0]
 all_goals try norm_num
 all_goals ring
def v49 (x:Shape):ℝ:=v11 x + v48 x
private theorem e49:v49 base=-2:=by norm_num [v49,e11, e48]
private theorem d49 (u:Shape):HasDerivAt (fun t=>v49 (ray u t)) ((-2)*(u 1) + (1)*(u 2) + (2)*(u 3)) 0:=by
 have H:=(d11 u).add (d48 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e11, e48]
 all_goals try norm_num
 all_goals ring
def v50 (x:Shape):ℝ:=v36 x * v1 x
private theorem e50:v50 base=0:=by norm_num [v50,e36, e1]
private theorem d50 (u:Shape):HasDerivAt (fun t=>v50 (ray u t)) ((2)*(u 0) + (-1)*(u 1) + (-2)*(u 2) + (-1)*(u 3)) 0:=by
 have H:=(d36 u).mul (d1 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e36, e1]
 all_goals try norm_num
 all_goals ring
def v51 (x:Shape):ℝ:=v49 x + v50 x
private theorem e51:v51 base=-2:=by norm_num [v51,e49, e50]
private theorem d51 (u:Shape):HasDerivAt (fun t=>v51 (ray u t)) ((2)*(u 0) + (-3)*(u 1) + (-1)*(u 2) + (1)*(u 3)) 0:=by
 have H:=(d49 u).add (d50 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e49, e50]
 all_goals try norm_num
 all_goals ring
def v52 (x:Shape):ℝ:=v27 x * v2 x
private theorem e52:v52 base=0:=by norm_num [v52,e27, e2]
private theorem d52 (u:Shape):HasDerivAt (fun t=>v52 (ray u t)) ((-1)*(u 2)) 0:=by
 have H:=(d27 u).mul (d2 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e27, e2]
 all_goals try norm_num
 all_goals ring
def v53 (x:Shape):ℝ:=v51 x + v52 x
private theorem e53:v53 base=-2:=by norm_num [v53,e51, e52]
private theorem d53 (u:Shape):HasDerivAt (fun t=>v53 (ray u t)) ((2)*(u 0) + (-3)*(u 1) + (-2)*(u 2) + (1)*(u 3)) 0:=by
 have H:=(d51 u).add (d52 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e51, e52]
 all_goals try norm_num
 all_goals ring
def v54 (x:Shape):ℝ:=v20 x * v3 x
private theorem e54:v54 base=0:=by norm_num [v54,e20, e3]
private theorem d54 (u:Shape):HasDerivAt (fun t=>v54 (ray u t)) ((2)*(u 0) + (1)*(u 1)) 0:=by
 have H:=(d20 u).mul (d3 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e20, e3]
 all_goals try norm_num
 all_goals ring
def v55 (x:Shape):ℝ:=v53 x + v54 x
private theorem e55:v55 base=-2:=by norm_num [v55,e53, e54]
private theorem d55 (u:Shape):HasDerivAt (fun t=>v55 (ray u t)) ((4)*(u 0) + (-2)*(u 1) + (-2)*(u 2) + (1)*(u 3)) 0:=by
 have H:=(d53 u).add (d54 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e53, e54]
 all_goals try norm_num
 all_goals ring
def v56 (x:Shape):ℝ:=v15 x * v11 x
private theorem e56:v56 base=0:=by norm_num [v56,e15, e11]
private theorem d56 (u:Shape):HasDerivAt (fun t=>v56 (ray u t)) (0) 0:=by
 have H:=(d15 u).mul (d11 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e15, e11]
 all_goals try norm_num
 all_goals ring
def v57 (x:Shape):ℝ:=v55 x + v56 x
private theorem e57:v57 base=-2:=by norm_num [v57,e55, e56]
private theorem d57 (u:Shape):HasDerivAt (fun t=>v57 (ray u t)) ((4)*(u 0) + (-2)*(u 1) + (-2)*(u 2) + (1)*(u 3)) 0:=by
 have H:=(d55 u).add (d56 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e55, e56]
 all_goals try norm_num
 all_goals ring
def v58 (x:Shape):ℝ:=-v57 x
private theorem e58:v58 base=2:=by norm_num [v58,e57]
private theorem d58 (u:Shape):HasDerivAt (fun t=>v58 (ray u t)) ((-4)*(u 0) + (2)*(u 1) + (2)*(u 2) + (-1)*(u 3)) 0:=by
 have H:=(d57 u).neg
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e57]
 all_goals try norm_num
 all_goals ring
def v59 (x:Shape):ℝ:=v58 x * v11 x
private theorem e59:v59 base=0:=by norm_num [v59,e58, e11]
private theorem d59 (u:Shape):HasDerivAt (fun t=>v59 (ray u t)) (0) 0:=by
 have H:=(d58 u).mul (d11 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e58, e11]
 all_goals try norm_num
 all_goals ring
def v60 (x:Shape):ℝ:=v11 x + v59 x
private theorem e60:v60 base=0:=by norm_num [v60,e11, e59]
private theorem d60 (u:Shape):HasDerivAt (fun t=>v60 (ray u t)) (0) 0:=by
 have H:=(d11 u).add (d59 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e11, e59]
 all_goals try norm_num
 all_goals ring
def v61 (x:Shape):ℝ:=-v60 x
private theorem e61:v61 base=0:=by norm_num [v61,e60]
private theorem d61 (u:Shape):HasDerivAt (fun t=>v61 (ray u t)) (0) 0:=by
 have H:=(d60 u).neg
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e60]
 all_goals try norm_num
 all_goals ring
def v62 (x:Shape):ℝ:=v58 x * v3 x
private theorem e62:v62 base=-2:=by norm_num [v62,e58, e3]
private theorem d62 (u:Shape):HasDerivAt (fun t=>v62 (ray u t)) ((4)*(u 0) + (-2)*(u 1) + (-2)*(u 2) + (3)*(u 3)) 0:=by
 have H:=(d58 u).mul (d3 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e58, e3]
 all_goals try norm_num
 all_goals ring
def v63 (x:Shape):ℝ:=v11 x + v62 x
private theorem e63:v63 base=-2:=by norm_num [v63,e11, e62]
private theorem d63 (u:Shape):HasDerivAt (fun t=>v63 (ray u t)) ((4)*(u 0) + (-2)*(u 1) + (-2)*(u 2) + (3)*(u 3)) 0:=by
 have H:=(d11 u).add (d62 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e11, e62]
 all_goals try norm_num
 all_goals ring
def v64 (x:Shape):ℝ:=v47 x * v11 x
private theorem e64:v64 base=0:=by norm_num [v64,e47, e11]
private theorem d64 (u:Shape):HasDerivAt (fun t=>v64 (ray u t)) (0) 0:=by
 have H:=(d47 u).mul (d11 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e47, e11]
 all_goals try norm_num
 all_goals ring
def v65 (x:Shape):ℝ:=v63 x + v64 x
private theorem e65:v65 base=-2:=by norm_num [v65,e63, e64]
private theorem d65 (u:Shape):HasDerivAt (fun t=>v65 (ray u t)) ((4)*(u 0) + (-2)*(u 1) + (-2)*(u 2) + (3)*(u 3)) 0:=by
 have H:=(d63 u).add (d64 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e63, e64]
 all_goals try norm_num
 all_goals ring
def v66 (x:Shape):ℝ:=-v65 x
private theorem e66:v66 base=2:=by norm_num [v66,e65]
private theorem d66 (u:Shape):HasDerivAt (fun t=>v66 (ray u t)) ((-4)*(u 0) + (2)*(u 1) + (2)*(u 2) + (-3)*(u 3)) 0:=by
 have H:=(d65 u).neg
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e65]
 all_goals try norm_num
 all_goals ring
def v67 (x:Shape):ℝ:=v58 x * v2 x
private theorem e67:v67 base=0:=by norm_num [v67,e58, e2]
private theorem d67 (u:Shape):HasDerivAt (fun t=>v67 (ray u t)) ((2)*(u 2)) 0:=by
 have H:=(d58 u).mul (d2 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e58, e2]
 all_goals try norm_num
 all_goals ring
def v68 (x:Shape):ℝ:=v11 x + v67 x
private theorem e68:v68 base=0:=by norm_num [v68,e11, e67]
private theorem d68 (u:Shape):HasDerivAt (fun t=>v68 (ray u t)) ((2)*(u 2)) 0:=by
 have H:=(d11 u).add (d67 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e11, e67]
 all_goals try norm_num
 all_goals ring
def v69 (x:Shape):ℝ:=v47 x * v3 x
private theorem e69:v69 base=-2:=by norm_num [v69,e47, e3]
private theorem d69 (u:Shape):HasDerivAt (fun t=>v69 (ray u t)) ((-2)*(u 0) + (-2)*(u 1) + (1)*(u 2) + (4)*(u 3)) 0:=by
 have H:=(d47 u).mul (d3 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e47, e3]
 all_goals try norm_num
 all_goals ring
def v70 (x:Shape):ℝ:=v68 x + v69 x
private theorem e70:v70 base=-2:=by norm_num [v70,e68, e69]
private theorem d70 (u:Shape):HasDerivAt (fun t=>v70 (ray u t)) ((-2)*(u 0) + (-2)*(u 1) + (3)*(u 2) + (4)*(u 3)) 0:=by
 have H:=(d68 u).add (d69 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e68, e69]
 all_goals try norm_num
 all_goals ring
def v71 (x:Shape):ℝ:=v36 x * v11 x
private theorem e71:v71 base=0:=by norm_num [v71,e36, e11]
private theorem d71 (u:Shape):HasDerivAt (fun t=>v71 (ray u t)) (0) 0:=by
 have H:=(d36 u).mul (d11 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e36, e11]
 all_goals try norm_num
 all_goals ring
def v72 (x:Shape):ℝ:=v70 x + v71 x
private theorem e72:v72 base=-2:=by norm_num [v72,e70, e71]
private theorem d72 (u:Shape):HasDerivAt (fun t=>v72 (ray u t)) ((-2)*(u 0) + (-2)*(u 1) + (3)*(u 2) + (4)*(u 3)) 0:=by
 have H:=(d70 u).add (d71 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e70, e71]
 all_goals try norm_num
 all_goals ring
def v73 (x:Shape):ℝ:=-v72 x
private theorem e73:v73 base=2:=by norm_num [v73,e72]
private theorem d73 (u:Shape):HasDerivAt (fun t=>v73 (ray u t)) ((2)*(u 0) + (2)*(u 1) + (-3)*(u 2) + (-4)*(u 3)) 0:=by
 have H:=(d72 u).neg
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e72]
 all_goals try norm_num
 all_goals ring
def v74 (x:Shape):ℝ:=v58 x * v1 x
private theorem e74:v74 base=2:=by norm_num [v74,e58, e1]
private theorem d74 (u:Shape):HasDerivAt (fun t=>v74 (ray u t)) ((-4)*(u 0) + (4)*(u 1) + (2)*(u 2) + (-1)*(u 3)) 0:=by
 have H:=(d58 u).mul (d1 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e58, e1]
 all_goals try norm_num
 all_goals ring
def v75 (x:Shape):ℝ:=v11 x + v74 x
private theorem e75:v75 base=2:=by norm_num [v75,e11, e74]
private theorem d75 (u:Shape):HasDerivAt (fun t=>v75 (ray u t)) ((-4)*(u 0) + (4)*(u 1) + (2)*(u 2) + (-1)*(u 3)) 0:=by
 have H:=(d11 u).add (d74 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e11, e74]
 all_goals try norm_num
 all_goals ring
def v76 (x:Shape):ℝ:=v47 x * v2 x
private theorem e76:v76 base=0:=by norm_num [v76,e47, e2]
private theorem d76 (u:Shape):HasDerivAt (fun t=>v76 (ray u t)) ((2)*(u 2)) 0:=by
 have H:=(d47 u).mul (d2 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e47, e2]
 all_goals try norm_num
 all_goals ring
def v77 (x:Shape):ℝ:=v75 x + v76 x
private theorem e77:v77 base=2:=by norm_num [v77,e75, e76]
private theorem d77 (u:Shape):HasDerivAt (fun t=>v77 (ray u t)) ((-4)*(u 0) + (4)*(u 1) + (4)*(u 2) + (-1)*(u 3)) 0:=by
 have H:=(d75 u).add (d76 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e75, e76]
 all_goals try norm_num
 all_goals ring
def v78 (x:Shape):ℝ:=v36 x * v3 x
private theorem e78:v78 base=0:=by norm_num [v78,e36, e3]
private theorem d78 (u:Shape):HasDerivAt (fun t=>v78 (ray u t)) ((-2)*(u 0) + (1)*(u 1) + (2)*(u 2) + (1)*(u 3)) 0:=by
 have H:=(d36 u).mul (d3 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e36, e3]
 all_goals try norm_num
 all_goals ring
def v79 (x:Shape):ℝ:=v77 x + v78 x
private theorem e79:v79 base=2:=by norm_num [v79,e77, e78]
private theorem d79 (u:Shape):HasDerivAt (fun t=>v79 (ray u t)) ((-6)*(u 0) + (5)*(u 1) + (6)*(u 2)) 0:=by
 have H:=(d77 u).add (d78 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e77, e78]
 all_goals try norm_num
 all_goals ring
def v80 (x:Shape):ℝ:=v27 x * v11 x
private theorem e80:v80 base=0:=by norm_num [v80,e27, e11]
private theorem d80 (u:Shape):HasDerivAt (fun t=>v80 (ray u t)) (0) 0:=by
 have H:=(d27 u).mul (d11 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e27, e11]
 all_goals try norm_num
 all_goals ring
def v81 (x:Shape):ℝ:=v79 x + v80 x
private theorem e81:v81 base=2:=by norm_num [v81,e79, e80]
private theorem d81 (u:Shape):HasDerivAt (fun t=>v81 (ray u t)) ((-6)*(u 0) + (5)*(u 1) + (6)*(u 2)) 0:=by
 have H:=(d79 u).add (d80 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e79, e80]
 all_goals try norm_num
 all_goals ring
def v82 (x:Shape):ℝ:=-v81 x
private theorem e82:v82 base=-2:=by norm_num [v82,e81]
private theorem d82 (u:Shape):HasDerivAt (fun t=>v82 (ray u t)) ((6)*(u 0) + (-5)*(u 1) + (-6)*(u 2)) 0:=by
 have H:=(d81 u).neg
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e81]
 all_goals try norm_num
 all_goals ring
def v83 (x:Shape):ℝ:=v58 x * v0 x
private theorem e83:v83 base=-2:=by norm_num [v83,e58, e0]
private theorem d83 (u:Shape):HasDerivAt (fun t=>v83 (ray u t)) ((6)*(u 0) + (-2)*(u 1) + (-2)*(u 2) + (1)*(u 3)) 0:=by
 have H:=(d58 u).mul (d0 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e58, e0]
 all_goals try norm_num
 all_goals ring
def v84 (x:Shape):ℝ:=v11 x + v83 x
private theorem e84:v84 base=-2:=by norm_num [v84,e11, e83]
private theorem d84 (u:Shape):HasDerivAt (fun t=>v84 (ray u t)) ((6)*(u 0) + (-2)*(u 1) + (-2)*(u 2) + (1)*(u 3)) 0:=by
 have H:=(d11 u).add (d83 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e11, e83]
 all_goals try norm_num
 all_goals ring
def v85 (x:Shape):ℝ:=v47 x * v1 x
private theorem e85:v85 base=2:=by norm_num [v85,e47, e1]
private theorem d85 (u:Shape):HasDerivAt (fun t=>v85 (ray u t)) ((2)*(u 0) + (4)*(u 1) + (-1)*(u 2) + (-2)*(u 3)) 0:=by
 have H:=(d47 u).mul (d1 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e47, e1]
 all_goals try norm_num
 all_goals ring
def v86 (x:Shape):ℝ:=v84 x + v85 x
private theorem e86:v86 base=0:=by norm_num [v86,e84, e85]
private theorem d86 (u:Shape):HasDerivAt (fun t=>v86 (ray u t)) ((8)*(u 0) + (2)*(u 1) + (-3)*(u 2) + (-1)*(u 3)) 0:=by
 have H:=(d84 u).add (d85 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e84, e85]
 all_goals try norm_num
 all_goals ring
def v87 (x:Shape):ℝ:=v36 x * v2 x
private theorem e87:v87 base=0:=by norm_num [v87,e36, e2]
private theorem d87 (u:Shape):HasDerivAt (fun t=>v87 (ray u t)) (0) 0:=by
 have H:=(d36 u).mul (d2 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e36, e2]
 all_goals try norm_num
 all_goals ring
def v88 (x:Shape):ℝ:=v86 x + v87 x
private theorem e88:v88 base=0:=by norm_num [v88,e86, e87]
private theorem d88 (u:Shape):HasDerivAt (fun t=>v88 (ray u t)) ((8)*(u 0) + (2)*(u 1) + (-3)*(u 2) + (-1)*(u 3)) 0:=by
 have H:=(d86 u).add (d87 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e86, e87]
 all_goals try norm_num
 all_goals ring
def v89 (x:Shape):ℝ:=v27 x * v3 x
private theorem e89:v89 base=1:=by norm_num [v89,e27, e3]
private theorem d89 (u:Shape):HasDerivAt (fun t=>v89 (ray u t)) ((1)*(u 0) + (2)*(u 1) + (1)*(u 2) + (-1)*(u 3)) 0:=by
 have H:=(d27 u).mul (d3 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e27, e3]
 all_goals try norm_num
 all_goals ring
def v90 (x:Shape):ℝ:=v88 x + v89 x
private theorem e90:v90 base=1:=by norm_num [v90,e88, e89]
private theorem d90 (u:Shape):HasDerivAt (fun t=>v90 (ray u t)) ((9)*(u 0) + (4)*(u 1) + (-2)*(u 2) + (-2)*(u 3)) 0:=by
 have H:=(d88 u).add (d89 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e88, e89]
 all_goals try norm_num
 all_goals ring
def v91 (x:Shape):ℝ:=v20 x * v11 x
private theorem e91:v91 base=0:=by norm_num [v91,e20, e11]
private theorem d91 (u:Shape):HasDerivAt (fun t=>v91 (ray u t)) (0) 0:=by
 have H:=(d20 u).mul (d11 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e20, e11]
 all_goals try norm_num
 all_goals ring
def v92 (x:Shape):ℝ:=v90 x + v91 x
private theorem e92:v92 base=1:=by norm_num [v92,e90, e91]
private theorem d92 (u:Shape):HasDerivAt (fun t=>v92 (ray u t)) ((9)*(u 0) + (4)*(u 1) + (-2)*(u 2) + (-2)*(u 3)) 0:=by
 have H:=(d90 u).add (d91 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e90, e91]
 all_goals try norm_num
 all_goals ring
def v93 (x:Shape):ℝ:=-v92 x
private theorem e93:v93 base=-1:=by norm_num [v93,e92]
private theorem d93 (u:Shape):HasDerivAt (fun t=>v93 (ray u t)) ((-9)*(u 0) + (-4)*(u 1) + (2)*(u 2) + (2)*(u 3)) 0:=by
 have H:=(d92 u).neg
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e92]
 all_goals try norm_num
 all_goals ring
def v94 (x:Shape):ℝ:=-v93 x
private theorem e94:v94 base=1:=by norm_num [v94,e93]
private theorem d94 (u:Shape):HasDerivAt (fun t=>v94 (ray u t)) ((9)*(u 0) + (4)*(u 1) + (-2)*(u 2) + (-2)*(u 3)) 0:=by
 have H:=(d93 u).neg
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e93]
 all_goals try norm_num
 all_goals ring
def v95 (x:Shape):ℝ:=(v10 x)⁻¹
private theorem e95:v95 base=-1:=by norm_num [v95,e10]
private theorem d95 (u:Shape):HasDerivAt (fun t=>v95 (ray u t)) ((-6)*(u 0) + (-2)*(u 1)) 0:=by
 have H:=(d10 u).inv (by rw [ray0,e10];norm_num)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e10]
 all_goals try norm_num
 all_goals ring
def v96 (x:Shape):ℝ:=v94 x * v95 x
private theorem e96:v96 base=-1:=by norm_num [v96,e94, e95]
private theorem d96 (u:Shape):HasDerivAt (fun t=>v96 (ray u t)) ((-15)*(u 0) + (-6)*(u 1) + (2)*(u 2) + (2)*(u 3)) 0:=by
 have H:=(d94 u).mul (d95 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e94, e95]
 all_goals try norm_num
 all_goals ring
def v97 (x:Shape):ℝ:=v12 x * v96 x
private theorem e97:v97 base=-1:=by norm_num [v97,e12, e96]
private theorem d97 (u:Shape):HasDerivAt (fun t=>v97 (ray u t)) ((-15)*(u 0) + (-6)*(u 1) + (2)*(u 2) + (2)*(u 3)) 0:=by
 have H:=(d12 u).mul (d96 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e12, e96]
 all_goals try norm_num
 all_goals ring
def v98 (x:Shape):ℝ:=v44 x + v97 x
private theorem e98:v98 base=-3:=by norm_num [v98,e44, e97]
private theorem d98 (u:Shape):HasDerivAt (fun t=>v98 (ray u t)) ((-17)*(u 0) + (-8)*(u 1) + (3)*(u 2) + (4)*(u 3)) 0:=by
 have H:=(d44 u).add (d97 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e44, e97]
 all_goals try norm_num
 all_goals ring
def v99 (x:Shape):ℝ:=-v98 x
private theorem e99:v99 base=3:=by norm_num [v99,e98]
private theorem d99 (u:Shape):HasDerivAt (fun t=>v99 (ray u t)) ((17)*(u 0) + (8)*(u 1) + (-3)*(u 2) + (-4)*(u 3)) 0:=by
 have H:=(d98 u).neg
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e98]
 all_goals try norm_num
 all_goals ring
def v100 (x:Shape):ℝ:=v99 x * v0 x
private theorem e100:v100 base=-3:=by norm_num [v100,e99, e0]
private theorem d100 (u:Shape):HasDerivAt (fun t=>v100 (ray u t)) ((-14)*(u 0) + (-8)*(u 1) + (3)*(u 2) + (4)*(u 3)) 0:=by
 have H:=(d99 u).mul (d0 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e99, e0]
 all_goals try norm_num
 all_goals ring
def v101 (x:Shape):ℝ:=v11 x + v100 x
private theorem e101:v101 base=-3:=by norm_num [v101,e11, e100]
private theorem d101 (u:Shape):HasDerivAt (fun t=>v101 (ray u t)) ((-14)*(u 0) + (-8)*(u 1) + (3)*(u 2) + (4)*(u 3)) 0:=by
 have H:=(d11 u).add (d100 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e11, e100]
 all_goals try norm_num
 all_goals ring
def v102 (x:Shape):ℝ:=v101 x + v50 x
private theorem e102:v102 base=-3:=by norm_num [v102,e101, e50]
private theorem d102 (u:Shape):HasDerivAt (fun t=>v102 (ray u t)) ((-12)*(u 0) + (-9)*(u 1) + (1)*(u 2) + (3)*(u 3)) 0:=by
 have H:=(d101 u).add (d50 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e101, e50]
 all_goals try norm_num
 all_goals ring
def v103 (x:Shape):ℝ:=v102 x + v52 x
private theorem e103:v103 base=-3:=by norm_num [v103,e102, e52]
private theorem d103 (u:Shape):HasDerivAt (fun t=>v103 (ray u t)) ((-12)*(u 0) + (-9)*(u 1) + (3)*(u 3)) 0:=by
 have H:=(d102 u).add (d52 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e102, e52]
 all_goals try norm_num
 all_goals ring
def v104 (x:Shape):ℝ:=v103 x + v54 x
private theorem e104:v104 base=-3:=by norm_num [v104,e103, e54]
private theorem d104 (u:Shape):HasDerivAt (fun t=>v104 (ray u t)) ((-10)*(u 0) + (-8)*(u 1) + (3)*(u 3)) 0:=by
 have H:=(d103 u).add (d54 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e103, e54]
 all_goals try norm_num
 all_goals ring
def v105 (x:Shape):ℝ:=v15 x * v96 x
private theorem e105:v105 base=-1:=by norm_num [v105,e15, e96]
private theorem d105 (u:Shape):HasDerivAt (fun t=>v105 (ray u t)) ((-14)*(u 0) + (-6)*(u 1) + (2)*(u 2) + (2)*(u 3)) 0:=by
 have H:=(d15 u).mul (d96 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e15, e96]
 all_goals try norm_num
 all_goals ring
def v106 (x:Shape):ℝ:=v104 x + v105 x
private theorem e106:v106 base=-4:=by norm_num [v106,e104, e105]
private theorem d106 (u:Shape):HasDerivAt (fun t=>v106 (ray u t)) ((-24)*(u 0) + (-14)*(u 1) + (2)*(u 2) + (5)*(u 3)) 0:=by
 have H:=(d104 u).add (d105 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e104, e105]
 all_goals try norm_num
 all_goals ring
def v107 (x:Shape):ℝ:=-v106 x
private theorem e107:v107 base=4:=by norm_num [v107,e106]
private theorem d107 (u:Shape):HasDerivAt (fun t=>v107 (ray u t)) ((24)*(u 0) + (14)*(u 1) + (-2)*(u 2) + (-5)*(u 3)) 0:=by
 have H:=(d106 u).neg
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e106]
 all_goals try norm_num
 all_goals ring
def v108 (x:Shape):ℝ:=v107 x * v96 x
private theorem e108:v108 base=-4:=by norm_num [v108,e107, e96]
private theorem d108 (u:Shape):HasDerivAt (fun t=>v108 (ray u t)) ((-84)*(u 0) + (-38)*(u 1) + (10)*(u 2) + (13)*(u 3)) 0:=by
 have H:=(d107 u).mul (d96 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e107, e96]
 all_goals try norm_num
 all_goals ring
def v109 (x:Shape):ℝ:=v11 x + v108 x
private theorem e109:v109 base=-4:=by norm_num [v109,e11, e108]
private theorem d109 (u:Shape):HasDerivAt (fun t=>v109 (ray u t)) ((-84)*(u 0) + (-38)*(u 1) + (10)*(u 2) + (13)*(u 3)) 0:=by
 have H:=(d11 u).add (d108 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e11, e108]
 all_goals try norm_num
 all_goals ring
def v110 (x:Shape):ℝ:=-v109 x
private theorem e110:v110 base=4:=by norm_num [v110,e109]
private theorem d110 (u:Shape):HasDerivAt (fun t=>v110 (ray u t)) ((84)*(u 0) + (38)*(u 1) + (-10)*(u 2) + (-13)*(u 3)) 0:=by
 have H:=(d109 u).neg
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e109]
 all_goals try norm_num
 all_goals ring
def v111 (x:Shape):ℝ:=v107 x * v3 x
private theorem e111:v111 base=-4:=by norm_num [v111,e107, e3]
private theorem d111 (u:Shape):HasDerivAt (fun t=>v111 (ray u t)) ((-24)*(u 0) + (-14)*(u 1) + (2)*(u 2) + (9)*(u 3)) 0:=by
 have H:=(d107 u).mul (d3 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e107, e3]
 all_goals try norm_num
 all_goals ring
def v112 (x:Shape):ℝ:=v11 x + v111 x
private theorem e112:v112 base=-4:=by norm_num [v112,e11, e111]
private theorem d112 (u:Shape):HasDerivAt (fun t=>v112 (ray u t)) ((-24)*(u 0) + (-14)*(u 1) + (2)*(u 2) + (9)*(u 3)) 0:=by
 have H:=(d11 u).add (d111 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e11, e111]
 all_goals try norm_num
 all_goals ring
def v113 (x:Shape):ℝ:=v99 x * v96 x
private theorem e113:v113 base=-3:=by norm_num [v113,e99, e96]
private theorem d113 (u:Shape):HasDerivAt (fun t=>v113 (ray u t)) ((-62)*(u 0) + (-26)*(u 1) + (9)*(u 2) + (10)*(u 3)) 0:=by
 have H:=(d99 u).mul (d96 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e99, e96]
 all_goals try norm_num
 all_goals ring
def v114 (x:Shape):ℝ:=v112 x + v113 x
private theorem e114:v114 base=-7:=by norm_num [v114,e112, e113]
private theorem d114 (u:Shape):HasDerivAt (fun t=>v114 (ray u t)) ((-86)*(u 0) + (-40)*(u 1) + (11)*(u 2) + (19)*(u 3)) 0:=by
 have H:=(d112 u).add (d113 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e112, e113]
 all_goals try norm_num
 all_goals ring
def v115 (x:Shape):ℝ:=-v114 x
private theorem e115:v115 base=7:=by norm_num [v115,e114]
private theorem d115 (u:Shape):HasDerivAt (fun t=>v115 (ray u t)) ((86)*(u 0) + (40)*(u 1) + (-11)*(u 2) + (-19)*(u 3)) 0:=by
 have H:=(d114 u).neg
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e114]
 all_goals try norm_num
 all_goals ring
def v116 (x:Shape):ℝ:=v107 x * v2 x
private theorem e116:v116 base=0:=by norm_num [v116,e107, e2]
private theorem d116 (u:Shape):HasDerivAt (fun t=>v116 (ray u t)) ((4)*(u 2)) 0:=by
 have H:=(d107 u).mul (d2 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e107, e2]
 all_goals try norm_num
 all_goals ring
def v117 (x:Shape):ℝ:=v11 x + v116 x
private theorem e117:v117 base=0:=by norm_num [v117,e11, e116]
private theorem d117 (u:Shape):HasDerivAt (fun t=>v117 (ray u t)) ((4)*(u 2)) 0:=by
 have H:=(d11 u).add (d116 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e11, e116]
 all_goals try norm_num
 all_goals ring
def v118 (x:Shape):ℝ:=v99 x * v3 x
private theorem e118:v118 base=-3:=by norm_num [v118,e99, e3]
private theorem d118 (u:Shape):HasDerivAt (fun t=>v118 (ray u t)) ((-17)*(u 0) + (-8)*(u 1) + (3)*(u 2) + (7)*(u 3)) 0:=by
 have H:=(d99 u).mul (d3 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e99, e3]
 all_goals try norm_num
 all_goals ring
def v119 (x:Shape):ℝ:=v117 x + v118 x
private theorem e119:v119 base=-3:=by norm_num [v119,e117, e118]
private theorem d119 (u:Shape):HasDerivAt (fun t=>v119 (ray u t)) ((-17)*(u 0) + (-8)*(u 1) + (7)*(u 2) + (7)*(u 3)) 0:=by
 have H:=(d117 u).add (d118 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e117, e118]
 all_goals try norm_num
 all_goals ring
def v120 (x:Shape):ℝ:=v36 x * v96 x
private theorem e120:v120 base=0:=by norm_num [v120,e36, e96]
private theorem d120 (u:Shape):HasDerivAt (fun t=>v120 (ray u t)) ((-2)*(u 0) + (1)*(u 1) + (2)*(u 2) + (1)*(u 3)) 0:=by
 have H:=(d36 u).mul (d96 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e36, e96]
 all_goals try norm_num
 all_goals ring
def v121 (x:Shape):ℝ:=v119 x + v120 x
private theorem e121:v121 base=-3:=by norm_num [v121,e119, e120]
private theorem d121 (u:Shape):HasDerivAt (fun t=>v121 (ray u t)) ((-19)*(u 0) + (-7)*(u 1) + (9)*(u 2) + (8)*(u 3)) 0:=by
 have H:=(d119 u).add (d120 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e119, e120]
 all_goals try norm_num
 all_goals ring
def v122 (x:Shape):ℝ:=-v121 x
private theorem e122:v122 base=3:=by norm_num [v122,e121]
private theorem d122 (u:Shape):HasDerivAt (fun t=>v122 (ray u t)) ((19)*(u 0) + (7)*(u 1) + (-9)*(u 2) + (-8)*(u 3)) 0:=by
 have H:=(d121 u).neg
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e121]
 all_goals try norm_num
 all_goals ring
def v123 (x:Shape):ℝ:=v107 x * v1 x
private theorem e123:v123 base=4:=by norm_num [v123,e107, e1]
private theorem d123 (u:Shape):HasDerivAt (fun t=>v123 (ray u t)) ((24)*(u 0) + (18)*(u 1) + (-2)*(u 2) + (-5)*(u 3)) 0:=by
 have H:=(d107 u).mul (d1 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e107, e1]
 all_goals try norm_num
 all_goals ring
def v124 (x:Shape):ℝ:=v11 x + v123 x
private theorem e124:v124 base=4:=by norm_num [v124,e11, e123]
private theorem d124 (u:Shape):HasDerivAt (fun t=>v124 (ray u t)) ((24)*(u 0) + (18)*(u 1) + (-2)*(u 2) + (-5)*(u 3)) 0:=by
 have H:=(d11 u).add (d123 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e11, e123]
 all_goals try norm_num
 all_goals ring
def v125 (x:Shape):ℝ:=v99 x * v2 x
private theorem e125:v125 base=0:=by norm_num [v125,e99, e2]
private theorem d125 (u:Shape):HasDerivAt (fun t=>v125 (ray u t)) ((3)*(u 2)) 0:=by
 have H:=(d99 u).mul (d2 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e99, e2]
 all_goals try norm_num
 all_goals ring
def v126 (x:Shape):ℝ:=v124 x + v125 x
private theorem e126:v126 base=4:=by norm_num [v126,e124, e125]
private theorem d126 (u:Shape):HasDerivAt (fun t=>v126 (ray u t)) ((24)*(u 0) + (18)*(u 1) + (1)*(u 2) + (-5)*(u 3)) 0:=by
 have H:=(d124 u).add (d125 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e124, e125]
 all_goals try norm_num
 all_goals ring
def v127 (x:Shape):ℝ:=v126 x + v78 x
private theorem e127:v127 base=4:=by norm_num [v127,e126, e78]
private theorem d127 (u:Shape):HasDerivAt (fun t=>v127 (ray u t)) ((22)*(u 0) + (19)*(u 1) + (3)*(u 2) + (-4)*(u 3)) 0:=by
 have H:=(d126 u).add (d78 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e126, e78]
 all_goals try norm_num
 all_goals ring
def v128 (x:Shape):ℝ:=v27 x * v96 x
private theorem e128:v128 base=1:=by norm_num [v128,e27, e96]
private theorem d128 (u:Shape):HasDerivAt (fun t=>v128 (ray u t)) ((16)*(u 0) + (8)*(u 1) + (-1)*(u 2) + (-2)*(u 3)) 0:=by
 have H:=(d27 u).mul (d96 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e27, e96]
 all_goals try norm_num
 all_goals ring
def v129 (x:Shape):ℝ:=v127 x + v128 x
private theorem e129:v129 base=5:=by norm_num [v129,e127, e128]
private theorem d129 (u:Shape):HasDerivAt (fun t=>v129 (ray u t)) ((38)*(u 0) + (27)*(u 1) + (2)*(u 2) + (-6)*(u 3)) 0:=by
 have H:=(d127 u).add (d128 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e127, e128]
 all_goals try norm_num
 all_goals ring
def v130 (x:Shape):ℝ:=-v129 x
private theorem e130:v130 base=-5:=by norm_num [v130,e129]
private theorem d130 (u:Shape):HasDerivAt (fun t=>v130 (ray u t)) ((-38)*(u 0) + (-27)*(u 1) + (-2)*(u 2) + (6)*(u 3)) 0:=by
 have H:=(d129 u).neg
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e129]
 all_goals try norm_num
 all_goals ring
def v131 (x:Shape):ℝ:=v107 x * v0 x
private theorem e131:v131 base=-4:=by norm_num [v131,e107, e0]
private theorem d131 (u:Shape):HasDerivAt (fun t=>v131 (ray u t)) ((-20)*(u 0) + (-14)*(u 1) + (2)*(u 2) + (5)*(u 3)) 0:=by
 have H:=(d107 u).mul (d0 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e107, e0]
 all_goals try norm_num
 all_goals ring
def v132 (x:Shape):ℝ:=v11 x + v131 x
private theorem e132:v132 base=-4:=by norm_num [v132,e11, e131]
private theorem d132 (u:Shape):HasDerivAt (fun t=>v132 (ray u t)) ((-20)*(u 0) + (-14)*(u 1) + (2)*(u 2) + (5)*(u 3)) 0:=by
 have H:=(d11 u).add (d131 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e11, e131]
 all_goals try norm_num
 all_goals ring
def v133 (x:Shape):ℝ:=v99 x * v1 x
private theorem e133:v133 base=3:=by norm_num [v133,e99, e1]
private theorem d133 (u:Shape):HasDerivAt (fun t=>v133 (ray u t)) ((17)*(u 0) + (11)*(u 1) + (-3)*(u 2) + (-4)*(u 3)) 0:=by
 have H:=(d99 u).mul (d1 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e99, e1]
 all_goals try norm_num
 all_goals ring
def v134 (x:Shape):ℝ:=v132 x + v133 x
private theorem e134:v134 base=-1:=by norm_num [v134,e132, e133]
private theorem d134 (u:Shape):HasDerivAt (fun t=>v134 (ray u t)) ((-3)*(u 0) + (-3)*(u 1) + (-1)*(u 2) + (1)*(u 3)) 0:=by
 have H:=(d132 u).add (d133 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e132, e133]
 all_goals try norm_num
 all_goals ring
def v135 (x:Shape):ℝ:=v134 x + v87 x
private theorem e135:v135 base=-1:=by norm_num [v135,e134, e87]
private theorem d135 (u:Shape):HasDerivAt (fun t=>v135 (ray u t)) ((-3)*(u 0) + (-3)*(u 1) + (-1)*(u 2) + (1)*(u 3)) 0:=by
 have H:=(d134 u).add (d87 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e134, e87]
 all_goals try norm_num
 all_goals ring
def v136 (x:Shape):ℝ:=v135 x + v89 x
private theorem e136:v136 base=0:=by norm_num [v136,e135, e89]
private theorem d136 (u:Shape):HasDerivAt (fun t=>v136 (ray u t)) ((-2)*(u 0) + (-1)*(u 1)) 0:=by
 have H:=(d135 u).add (d89 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e135, e89]
 all_goals try norm_num
 all_goals ring
def v137 (x:Shape):ℝ:=v20 x * v96 x
private theorem e137:v137 base=0:=by norm_num [v137,e20, e96]
private theorem d137 (u:Shape):HasDerivAt (fun t=>v137 (ray u t)) ((2)*(u 0) + (1)*(u 1)) 0:=by
 have H:=(d20 u).mul (d96 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e20, e96]
 all_goals try norm_num
 all_goals ring
def v138 (x:Shape):ℝ:=v136 x + v137 x
private theorem e138:v138 base=0:=by norm_num [v138,e136, e137]
private theorem d138 (u:Shape):HasDerivAt (fun t=>v138 (ray u t)) (0) 0:=by
 have H:=(d136 u).add (d137 u)
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e136, e137]
 all_goals try norm_num
 all_goals ring
def v139 (x:Shape):ℝ:=-v138 x
private theorem e139:v139 base=0:=by norm_num [v139,e138]
private theorem d139 (u:Shape):HasDerivAt (fun t=>v139 (ray u t)) (0) 0:=by
 have H:=(d138 u).neg
 convert H using 1 <;> try rfl
 all_goals try simp only [ray0,e138]
 all_goals try norm_num
 all_goals ring
def constant:Shape→ℝ:=v96
theorem constant_at_center : constant base=-1:=e96
theorem constant_direction (u:Shape):HasDerivAt (fun t=>constant (ray u t)) ((-15)*(u 0) + (-6)*(u 1) + (2)*(u 2) + (2)*(u 3)) 0:=d96 u
def F0:Shape→ℝ:=v107
theorem F0_at_center : F0 base=4:=e107
theorem F0_direction (u:Shape):HasDerivAt (fun t=>F0 (ray u t)) ((24)*(u 0) + (14)*(u 1) + (-2)*(u 2) + (-5)*(u 3)) 0:=d107 u
def F1:Shape→ℝ:=v99
theorem F1_at_center : F1 base=3:=e99
theorem F1_direction (u:Shape):HasDerivAt (fun t=>F1 (ray u t)) ((17)*(u 0) + (8)*(u 1) + (-3)*(u 2) + (-4)*(u 3)) 0:=d99 u
def F2:Shape→ℝ:=v36
theorem F2_at_center : F2 base=0:=e36
theorem F2_direction (u:Shape):HasDerivAt (fun t=>F2 (ray u t)) ((2)*(u 0) + (-1)*(u 1) + (-2)*(u 2) + (-1)*(u 3)) 0:=d36 u
def F3:Shape→ℝ:=v27
theorem F3_at_center : F3 base=-1:=e27
theorem F3_direction (u:Shape):HasDerivAt (fun t=>F3 (ray u t)) ((-1)*(u 0) + (-2)*(u 1) + (-1)*(u 2)) 0:=d27 u
def F4:Shape→ℝ:=v20
theorem F4_at_center : F4 base=0:=e20
theorem F4_direction (u:Shape):HasDerivAt (fun t=>F4 (ray u t)) ((-2)*(u 0) + (-1)*(u 1)) 0:=d20 u
def F5:Shape→ℝ:=v15
theorem F5_at_center : F5 base=1:=e15
theorem F5_direction (u:Shape):HasDerivAt (fun t=>F5 (ray u t)) ((-1)*(u 0)) 0:=d15 u
def F6:Shape→ℝ:=v12
theorem F6_at_center : F6 base=1:=e12
theorem F6_direction (u:Shape):HasDerivAt (fun t=>F6 (ray u t)) (0) 0:=d12 u
def res0:Shape→ℝ:=v110
theorem res0_at_center : res0 base=4:=e110
theorem res0_direction (u:Shape):HasDerivAt (fun t=>res0 (ray u t)) ((84)*(u 0) + (38)*(u 1) + (-10)*(u 2) + (-13)*(u 3)) 0:=d110 u
def res1:Shape→ℝ:=v115
theorem res1_at_center : res1 base=7:=e115
theorem res1_direction (u:Shape):HasDerivAt (fun t=>res1 (ray u t)) ((86)*(u 0) + (40)*(u 1) + (-11)*(u 2) + (-19)*(u 3)) 0:=d115 u
def s:Shape→ℝ:=v122
theorem s_at_center : s base=3:=e122
theorem s_direction (u:Shape):HasDerivAt (fun t=>s (ray u t)) ((19)*(u 0) + (7)*(u 1) + (-9)*(u 2) + (-8)*(u 3)) 0:=d122 u
def r:Shape→ℝ:=v130
theorem r_at_center : r base=-5:=e130
theorem r_direction (u:Shape):HasDerivAt (fun t=>r (ray u t)) ((-38)*(u 0) + (-27)*(u 1) + (-2)*(u 2) + (6)*(u 3)) 0:=d130 u
def fourth:Shape→ℝ:=v139
theorem fourth_at_center : fourth base=0:=e139
theorem fourth_direction (u:Shape):HasDerivAt (fun t=>fourth (ray u t)) (0) 0:=d139 u
#print axioms constant_direction
#print axioms r_direction
#print axioms s_direction
end
end StructureCompetition.Physical45.CompensationRoots.PureShape
