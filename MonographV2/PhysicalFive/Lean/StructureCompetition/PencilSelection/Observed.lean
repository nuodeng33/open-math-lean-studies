module

public import StructureCompetition.PencilSelection.Center

/-!
# From arbitrary real gate operands to the quadratic eliminant

There are no normalizations of either operand. In particular an
operand can have zero coefficient on the highest register.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology ThreeShared
open scoped Polynomial
noncomputable section

def combo (D : Data) (r a b c d : ℝ) : ℝ[X] :=
  C r*D.t + C a*D.h + C b*D.q + C c*X^2 + C d*X

variable {D : Data} {l : Reader}

theorem combo_exists {p : ℝ[X]} (hp : p ∈ D.v) :
    ∃ r a b c d u : ℝ, p = combo D r a b c d + C u := by
  obtain ⟨y₀,h₀,r,rfl⟩ := mem_augment.mp hp
  obtain ⟨y₁,h₁,a,rfl⟩ := mem_augment.mp h₀
  obtain ⟨y₂,h₂,b,rfl⟩ := mem_augment.mp h₁
  obtain ⟨y₃,h₃,c,rfl⟩ := mem_augment.mp h₂
  obtain ⟨y₄,h₄,d,rfl⟩ := mem_augment.mp h₃
  obtain ⟨u,rfl⟩ := mem_span_singleton.mp h₄
  refine ⟨r,a,b,c,d,u,?_⟩
  simp only [combo,smul_eq_C_mul,Data.q]
  ring

theorem combo_mem (D : Data) (r a b c d : ℝ) : combo D r a b c d ∈ D.v :=
  D.v.add_mem (D.v.add_mem (D.v.add_mem (D.v.add_mem (mul_C_mem r (D_T D))
    (mul_C_mem a (u_v D (D_H D)))) (mul_C_mem b (e_v D (D_Q D))))
      (mul_C_mem c (e_v D (D_S D)))) (mul_C_mem d (e_v D (D_X D)))

theorem combo_mul (D : Data) (r s a b c d e f g h : ℝ) :
    combo D r a b c d * combo D s e f g h =
      C (r*s)*(D.t*D.t) + C (r*e+s*a)*(D.t*D.h) +
      C (r*f+s*b)*(D.t*D.q) + C (r*g+s*c)*(D.t*X^2) + C (r*h+s*d)*(D.t*X) +
      C (a*e)*(D.h*D.h) + C (a*f+e*b)*(D.h*D.q) +
      C (a*g+e*c)*(D.h*X^2) + C (a*h+e*d)*(D.h*X) +
      C (b*f)*(D.q*D.q) + C (b*g+f*c)*(D.q*X^2) + C (b*h+f*d)*(D.q*X) +
      C (c*g)*X^4 + C (c*h+g*d)*X^3 + C (d*h)*X^2 := by
  simp only [combo,map_mul,map_add]
  ring

theorem Reads.four_zero (hl : Reads D l) (i : Label) : l i (X^4) = 0 := by
  have hh := hl.old i (e_v D (D_Q D))
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hc⟩ := hl.cols i
  simpa only [Data.q,tilted,← smul_eq_C_mul,map_add,map_smul,hc,smul_zero,add_zero] using hh

def weigh (i : Label) (z : Trace ℝ) : ℝ :=
  z.m * bit i .rowM + z.a * bit i .rowA + z.b * bit i .rowB + z.c * bit i .rowC +
  z.d * bit i .rowD + z.p * bit i .rowP + z.i * bit i .rowI + z.j * bit i .rowJ +
  z.x * bit i .rowX + z.y * bit i .rowY

theorem trace_eq {p : ℝ[X]} {z : Trace ℝ} (he : ∀ i, l i p = weigh i z) : trace l p = z := by
  simp [trace,he,weigh,bit]

theorem Reads.combo_value (hl : Reads D l) (r s a b c d e f g h : ℝ) (i : Label) :
    l i (combo D r a b c d * combo D s e f g h) =
      weigh i (multiplyTrace (gauge D l) r s a b c d e f g h) := by
  obtain ⟨hb,hm,ha,hc,hd,hp,hi,hj,hx,hy,hz⟩ := hl.cols i
  rw [combo_mul]
  simp only [← smul_eq_C_mul]
  simp only [map_add,map_smul,smul_eq_mul,
    hb,hm,ha,hc,hd,hp,hi,hj,hx,hy,hz,hl.old i (e_v D (D_S D)),hl.four_zero i,
    hl.quartic_square i,hl.cross i,weigh,multiplyTrace]
  ring

theorem Reads.product_trace (hl : Reads D l) {p : ℝ[X]} (hp : oneProduct D.v p) :
    ∃ r s a b c d e f g h, trace l p = multiplyTrace (gauge D l) r s a b c d e f g h := by
  obtain ⟨x,hx,y,hy,he⟩ := hp
  obtain ⟨r,a,b,c,d,u,rfl⟩ := combo_exists hx
  obtain ⟨s,e,f,g,h,v,rfl⟩ := combo_exists hy
  let M := combo D r a b c d
  let N := combo D s e f g h
  have hm : M ∈ D.v := combo_mem _ _ _ _ _ _
  have ht : p-M*N ∈ D.v := by
    rw [show p-M*N = p-(M+C u)*(N+C v) + C u*(N+C v) + C v*M by ring]
    exact D.v.add_mem (D.v.add_mem he (mul_C_mem u hy)) (mul_C_mem v hm)
  refine ⟨r,s,a,b,c,d,e,f,g,h,trace_eq fun i => ?_⟩
  have hz := hl.old i ht
  rw [map_sub,sub_eq_zero] at hz
  exact hz.trans (hl.combo_value _ _ _ _ _ _ _ _ _ _ i)

theorem Reads.vanish (hl : Reads D l) {p : ℝ[X]} (hp : oneProduct D.v p) :
    obstruction (gauge D l) (trace l p) = 0 := by
  obtain ⟨r,s,a,b,c,d,e,f,g,h,he⟩ := hl.product_trace hp
  rw [he,obstruction_zero]

end
end StructureCompetition.PencilSelection
