module

public import Generic32.Pivots

@[expose] public section

namespace MultiplicationBudget.Degree32BLinear
open Polynomial MultiplicationBudget.Normal
noncomputable section

local macro "bmem" : tactic => `(tactic| repeat' first | assumption | apply scaled | apply scalarMem | apply Submodule.sub_mem | apply Submodule.add_mem | apply Submodule.neg_mem)

private theorem guard_normal (u v w s t b₀ b₁ b₂ b₄ d₈ d₆ d₅ d₄ d₃ d₂ d₁ d₀ : ℝ) :
    guardAt (oct u v w+low b₀ b₁ b₂ b₄) (twelve u v w s t d₈ d₆ d₅ d₄ d₃ d₂ d₁ d₀) =
      prefixDelta u v w s t := by
  rw [prefixDelta_eq]
  simp only [guardAt,oct,low,twelve,coeff_add,coeff_C_mul,coeff_X_pow,coeff_C,coeff_X]
  norm_num

private def nzRow (g : ℝ[X]) (b e f l : ℝ) : ℝ[X] :=
  C b*X+C e*(X*X)+C f*X^4+C l*g

private theorem toRow {g p : ℝ[X]} (hp : p ∈ W5 g) :
    ∃ a b e f l : ℝ, p=C a+nzRow g b e f l := by
  obtain ⟨a,b,e,f,l,eq⟩ := repr5 hp
  refine ⟨a,b,e,f,l,?_⟩
  rw [eq]; simp only [low,nzRow,sq]; abel

private theorem rowMem (g : ℝ[X]) (b e f l : ℝ) : nzRow g b e f l ∈ W5 g := by
  obtain ⟨_,hx,h₂,h₄,hg⟩ := inW5 g
  have hh : (X*X:ℝ[X]) ∈ W5 g := by simpa only [sq] using h₂
  unfold nzRow; bmem

private theorem compile_last {p c d g f u v r : ℝ[X]} (k j : ℝ)
    (hc : c ∈ W5 g) (hf : f ∈ W5 g) (hu : u ∈ W5 g) (hv : v ∈ W5 g) (hr : r ∈ W5 g)
    (hp : p = c*(d+f+C j)^2+(d+f+C j)*(c*u+v)+r) :
    ∃ u₁ u₂ u₄ uc v₁ v₂ v₄ vc r₀ r₁ r₂ r₄ rc a : ℝ,
    let e := (c-C k)*(d+nzRow g u₁ u₂ u₄ uc)
    p = C r₀+nzRow g r₁ r₂ r₄ rc + C a*d + C j*e +
      (d+f)*(e+nzRow g v₁ v₂ v₄ vc+C k*d) := by
  have h₀ := (inW5 g).1
  obtain ⟨u₀,u₁,u₂,u₄,uc,hU⟩ := toRow ((W5 g).add_mem ((W5 g).add_mem hf (scalarMem _ h₀)) hu)
  let U := nzRow g u₁ u₂ u₄ uc
  obtain ⟨v₀,v₁,v₂,v₄,vc,hV⟩ := toRow ((W5 g).add_mem
    ((W5 g).add_mem (scaled k (rowMem g u₁ u₂ u₄ uc)) (scaled u₀ hc)) hv)
  let V := nzRow g v₁ v₂ v₄ vc
  obtain ⟨r₀,r₁,r₂,r₄,rc,hR⟩ := toRow ((W5 g).add_mem ((W5 g).add_mem hr
    (scaled j (rowMem g v₁ v₂ v₄ vc))) (scaled v₀ ((W5 g).add_mem hf (scalarMem _ h₀))))
  change f+C j+u=C u₀+U at hU
  change C k*U+C u₀*c+v=C v₀+V at hV
  change r+C j*V+C v₀*(f+C j)=_ at hR
  refine ⟨u₁,u₂,u₄,uc,v₁,v₂,v₄,vc,r₀,r₁,r₂,r₄,rc,j*k+v₀,?_⟩
  rw [hp,← hR,map_add,map_mul]
  change _ = _ + C j*((c-C k)*(d+U)) + (d+f)*((c-C k)*(d+U)+V+C k*d)
  linear_combination (c*(d+f+C j))*hU + (d+f+C j)*hV

/-- The inverse constructs weights in the actual 35-parameter product20
wire and recovers exactly the specified octic and degree-twelve registers. -/
theorem wire_of_peel_zero (p : ℝ[X]) (u v w s t b₀ b₁ b₂ b₄ d₈ d₆ d₅ d₄ d₃ d₂ d₁ d₀ : ℝ)
    (hΔ : prefixDelta u v w s t ≠ 0)
    (hr : (residual p u v w s t b₀ b₁ b₂ b₄ d₈ d₆ d₅ d₄ d₃ d₂ d₁ d₀)=0) :
    ∃ z : Fin 35 → ℝ, p = Rank32.wire .product20 (fun i => C (z i)) X ∧
      wireC z=oct u v w+low b₀ b₁ b₂ b₄ ∧
      wireD z=twelve u v w s t d₈ d₆ d₅ d₄ d₃ d₂ d₁ d₀ ∧ z 34=1 ∧ z 0+z 1=0 := by
  obtain ⟨A,B,E,L,l₀,l₁,l₂,l₄,pre⟩ := prefix_section _ _ _ _ _ _ _ _ _ _ _ _ _ hΔ
  obtain ⟨a,b,e,f,m,n,octeq⟩ := octic_gate u v w
  let h := oct u v w
  let g := h+C m*X^4+C n*X^2
  let c := h+low b₀ b₁ b₂ b₄
  let d := (h+C A*X^4+C B*X^2+C E*X)*(X^4+C s*X^2+C t*X)
  let off := nzRow g l₁ (l₂-L*n) (l₄-L*m) L
  let D := twelve u v w s t d₈ d₆ d₅ d₄ d₃ d₂ d₁ d₀
  have eD : D=d+off+C l₀ := by
    change D=d+C L*h+low l₀ l₁ l₂ l₄ at pre
    rw [pre]; simp only [off,nzRow,g,low,map_sub,map_mul,sq]; ring
  have eC : c-C b₀ = g+C b₁*X+C (b₂-n)*(X*X)+C (b₄-m)*X^4 := by
    simp only [c,g,low,map_sub,sq]; ring
  obtain ⟨h₀,hx,h₂,h₄,hg⟩ := inW5 g
  have hxx : (X*X:ℝ[X]) ∈ W5 g := by simpa only [sq] using h₂
  have cm : c ∈ W5 g := by
    rw [show c=(c-C b₀)+C b₀ by abel,eC]; bmem
  have ⟨cc,dd⟩ := normal_top u v w s t b₀ b₁ b₂ b₄ d₈ d₆ d₅ d₄ d₃ d₂ d₁ d₀
  change (peel (bBasis c D) (p-c*D^2)).2=0 at hr
  obtain ⟨ws,_,eq⟩ := (bModel_iff p c D cc.monic dd.monic cc.deg dd.deg).mp hr
  obtain ⟨U,hU,V,hV,R,hR,read⟩ := bReadout h₀ hx h₂ h₄ cm (d:=D) ws
  rw [read,eD] at eq
  have pn : p=c*(d+off+C l₀)^2+(d+off+C l₀)*(c*U+V)+R := by rw [eq]; abel
  obtain ⟨u₁,u₂,u₄,uc,v₁,v₂,v₄,vc,r₀,r₁,r₂,r₄,rc,z₃₂,finalEq⟩ :=
    compile_last b₀ l₀ cm (rowMem g l₁ (l₂-L*n) (l₄-L*m) L) hU hV hR pn
  let z : Fin 35 → ℝ := ![0,0,a,b,e,f,t,s,E,B-n,A-m,b₁,b₂-n,b₄-m,
    u₁,u₂,u₄,uc,l₁,l₂-L*n,l₄-L*m,L,v₁,v₂,v₄,vc,b₀,r₀,r₁,r₂,r₄,rc,z₃₂,l₀,1]
  have z4 : q4 z = X^4 := by change (X*X+C 0*X)*(X*X+C 0*X)=_; simp; ring
  have z8 : q8 z=g := by
    change (q4 z+C a*X+C b*(X*X))*(q4 z+C e*X+C f*(X*X))=_
    rw [z4,← sq]; exact octeq
  have z12 : q12 z=d := by
    change (q4 z+C t*X+C s*(X*X))*(q8 z+C E*X+C (B-n)*(X*X)+C (A-m)*q4 z)=_
    rw [z4,z8]
    simp only [g,d,map_sub,sq]; ring
  refine ⟨z,?_,?_,?_,rfl,show (0:ℝ)+0=0 by norm_num⟩
  · change p=C r₀+C r₁*X+C r₂*(X*X)+C r₄*q4 z+C rc*q8 z+C z₃₂*q12 z+
      C l₀*((q8 z+C b₁*X+C (b₂-n)*(X*X)+C (b₄-m)*q4 z)*
      (q12 z+C u₁*X+C u₂*(X*X)+C u₄*q4 z+C uc*q8 z))+
      C 1*((q12 z+C l₁*X+C (l₂-L*n)*(X*X)+C (l₄-L*m)*q4 z+C L*q8 z)*
      ((q8 z+C b₁*X+C (b₂-n)*(X*X)+C (b₄-m)*q4 z)*
      (q12 z+C u₁*X+C u₂*(X*X)+C u₄*q4 z+C uc*q8 z)+
      C v₁*X+C v₂*(X*X)+C v₄*q4 z+C vc*q8 z+C b₀*q12 z))
    rw [z4,z8,z12,← eC,map_one,one_mul]
    simpa only [nzRow,off,add_assoc] using finalEq
  · change q8 z+C b₁*X+C (b₂-n)*(X*X)+C (b₄-m)*q4 z+C b₀=c
    rw [z8,z4,← eC]; abel
  · change q12 z+C l₁*X+C (l₂-L*n)*(X*X)+C (l₄-L*m)*q4 z+C L*q8 z+C l₀=D
    rw [z12,z4,z8,eD]; dsimp only [off,nzRow]; abel

/-- The projected guard is existential in weights. A target may have other
representations with a vanishing guard. -/
def GuardedProduct20 (p : ℝ[X]) : Prop :=
  ∃ z : Fin 35 → ℝ, p=Rank32.wire .product20 (fun i=>C (z i)) X ∧ guardAt (wireC z) (wireD z) ≠ 0

def GuardedEffective (p : ℝ[X]) : Prop :=
  ∃ u v w s t b₀ b₁ b₂ b₄ d₈ d₆ d₅ d₄ d₃ d₂ d₁ d₀ : ℝ,
    prefixDelta u v w s t ≠ 0 ∧ residual p u v w s t b₀ b₁ b₂ b₄ d₈ d₆ d₅ d₄ d₃ d₂ d₁ d₀ = 0

theorem guarded_product20_iff (p : ℝ[X]) (hm : p.coeff 32=1) (hc : p.coeff 31=0) :
    GuardedProduct20 p ↔ GuardedEffective p := by
  constructor
  · rintro ⟨z,rfl,guard⟩
    have ⟨a,b⟩ := wire_heads z
    have one := a.symm.trans hm
    rw [one,one_mul,hc] at b
    obtain ⟨u,v,w,s,t,b₀,b₁,b₂,b₄,d₈,d₆,d₅,d₄,d₃,d₂,d₁,d₀,hC,hD⟩ :=
      wire_prefix_coordinates z (by linarith only [b])
    rw [hC,hD,guard_normal] at guard
    refine ⟨u,v,w,s,t,b₀,b₁,b₂,b₄,d₈,d₆,d₅,d₄,d₃,d₂,d₁,d₀,guard,?_⟩
    have ⟨c,d⟩ := normal_top u v w s t b₀ b₁ b₂ b₄ d₈ d₆ d₅ d₄ d₃ d₂ d₁ d₀
    apply (bModel_iff _ _ _ c.monic d.monic c.deg d.deg).mpr
    simpa only [← hC,← hD] using product20_centered z hm hc
  · rintro ⟨u,v,w,s,t,b₀,b₁,b₂,b₄,d₈,d₆,d₅,d₄,d₃,d₂,d₁,d₀,guard,h⟩
    obtain ⟨z,eq,hC,hD,_,_⟩ := wire_of_peel_zero p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ guard h
    exact ⟨z,eq,by rwa [hC,hD,guard_normal]⟩

/-- Removing Δ=0 from the *source of the B chart* preserves its closure in
the ordinary topology on all 33 real coefficient coordinates. -/
def centeredBOutputs : Set (Fin 33 → ℝ) :=
  {y | ∃ z : Fin 35 → ℝ, z 34=1 ∧ z 0+z 1=0 ∧
    ∀ i : Fin 33, y i=(Rank32.wire .product20 (fun i=>C (z i)) X).coeff i}

def guardedBOutputs : Set (Fin 33 → ℝ) :=
  {y | ∃ p : ℝ[X], GuardedEffective p ∧ ∀ i : Fin 33, y i=p.coeff i}

private theorem approachable (u v w s t : ℝ) :
    (0:ℝ) ∈ closure {e : ℝ | prefixDelta u v w (s+e) (t+e) ≠ 0} := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have witness (x : ℝ) (hx : 0<x) (le : x<ε) (nz : prefixDelta u v w (s+x) (t+x) ≠ 0) :
      ∃ y ∈ {e : ℝ | prefixDelta u v w (s+e) (t+e) ≠ 0}, dist 0 y < ε :=
    ⟨x,nz,by simpa only [Real.dist_eq,zero_sub,abs_neg,abs_of_pos hx] using le⟩
  by_cases a : prefixDelta u v w (s+ε/4) (t+ε/4) = 0
  · by_cases b : prefixDelta u v w (s+ε/2) (t+ε/2) = 0
    · apply witness (3*ε/4) (by linarith) (by linarith)
      intro c
      unfold prefixDelta at a b c
      have eq : ε^2/4=0 := by linear_combination a-2*b+c
      nlinarith [sq_pos_of_pos hε]
    · exact witness _ (by linarith) (by linarith) b
  · exact witness _ (by linarith) (by linarith) a

theorem closure_guardedBOutputs : closure guardedBOutputs = closure centeredBOutputs := by
  apply le_antisymm
  · apply closure_mono
    rintro y ⟨p,⟨u,v,w,s,t,b₀,b₁,b₂,b₄,d₈,d₆,d₅,d₄,d₃,d₂,d₁,d₀,guard,hr⟩,ey⟩
    obtain ⟨z,eq,_,_,one,center⟩ := wire_of_peel_zero p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ guard hr
    exact ⟨z,one,center,fun i => (ey i).trans (congrArg (fun q : ℝ[X] => q.coeff i) eq)⟩
  · apply closure_minimal _ isClosed_closure
    rintro y ⟨z,one,center,ey⟩
    let p : ℝ[X] := Rank32.wire .product20 (fun i=>C (z i)) X
    have ⟨top,sub⟩ := wire_heads z
    have p32 : p.coeff 32=1 := top.trans one
    have p31 : p.coeff 31=0 := by simpa only [center,mul_zero] using sub
    obtain ⟨u,v,w,s,t,b₀,b₁,b₂,b₄,d₈,d₆,d₅,d₄,d₃,d₂,d₁,d₀,hr⟩ :=
      product20_gives_zero_remainder z p rfl p32 p31
    let c := oct u v w+low b₀ b₁ b₂ b₄
    let d := twelve u v w s t d₈ d₆ d₅ d₄ d₃ d₂ d₁ d₀
    have ⟨ch,dh⟩ := normal_top u v w s t b₀ b₁ b₂ b₄ d₈ d₆ d₅ d₄ d₃ d₂ d₁ d₀
    change (peel (bBasis c d) (p-c*d^2)).2=0 at hr
    obtain ⟨weights,_,rep⟩ := (bModel_iff p c d ch.monic dh.monic ch.deg dh.deg).mp hr
    obtain ⟨h₀,hx,h₂,h₄,hm⟩ := inW5 c
    obtain ⟨U,hU,V,hV,R,hR,final⟩ := bReadout h₀ hx h₂ h₄ hm (d:=d) weights
    rw [final] at rep
    let A : ℝ[X] := X^10+X^9+C (u+v)*X^7
    let D (e : ℝ) := d+C e*A
    let F (e : ℝ) := c*(D e)^2+D e*(c*U+V)+R
    let coord (e : ℝ) (i : Fin 33) := (F e).coeff i
    have atZero : coord 0=y := by
      funext i
      change (F 0).coeff i=y i
      rw [ey i]; change (F 0).coeff i=p.coeff i
      rw [rep]; simp [F,D,add_assoc]
    have expand (e : ℝ) : F e = p+C e*(2*c*d*A+A*(c*U+V))+C (e^2)*(c*A^2) := by
      rw [rep]; simp only [F,D,map_pow]; ring
    have cont : Continuous coord := by
      apply continuous_pi
      intro i
      change Continuous fun e => (F e).coeff i
      simp_rw [expand,coeff_add,coeff_C_mul]
      fun_prop
    let S := {e : ℝ | prefixDelta u v w (s+e) (t+e) ≠ 0}
    have incl : coord '' S ⊆ guardedBOutputs := by
      rintro _ ⟨e,he,rfl⟩
      refine ⟨F e,⟨u,v,w,s+e,t+e,b₀,b₁,b₂,b₄,d₈,d₆,d₅,d₄,d₃,d₂,d₁,d₀,he,?_⟩,fun _=>rfl⟩
      have equalD : twelve u v w (s+e) (t+e) d₈ d₆ d₅ d₄ d₃ d₂ d₁ d₀=D e := by
        simp only [D,d,A,twelve,map_add,map_mul]; ring
      have ⟨cm,dm⟩ := normal_top u v w (s+e) (t+e) b₀ b₁ b₂ b₄ d₈ d₆ d₅ d₄ d₃ d₂ d₁ d₀
      apply (bModel_iff _ _ _ cm.monic dm.monic cm.deg dm.deg).mpr
      rw [equalD]
      exact fourteen hU hV hR rfl
    rw [← atZero]
    apply closure_mono incl
    apply image_closure_subset_closure_image cont
    exact ⟨0,approachable u v w s t,rfl⟩

end
end MultiplicationBudget.Degree32BLinear
