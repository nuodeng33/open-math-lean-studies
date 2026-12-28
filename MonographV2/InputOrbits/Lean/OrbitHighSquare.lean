import OrbitHighOne

/-! Square completion for a high output after exactly two extra products.
The free readout along the first product is absorbed into the middle factor.
The remaining old difference can be made to vanish at zero. -/
namespace MF25.FullOrbit
open Polynomial StructureCompetition.PencilSelection StructureCompetition.PrefixFamilies
open scoped Polynomial
noncomputable section
set_option maxHeartbeats 1450000
set_option maxRecDepth 10000
variable {V : Reg} {h : ℕ} {Y M : ℝ[X]}

private theorem oldC (one : (1:ℝ[X]) ∈ V) (s : ℝ) : C s ∈ V := by
  simpa using mul_C_mem s one

theorem line.two_last (run : line V 2 Y) :
    ∃ B : ℝ[X], line V 1 B ∧ line (augment V B) 1 Y := by
  obtain ⟨W,p,hY⟩ := run
  cases p with
  | gate h0 hu hw =>
    cases h0 with
    | gate first ha hb =>
      cases first
      exact ⟨_,⟨_,Program.start.gate ha hb,new_mem _ _⟩,_,Program.start.gate hu hw,hY⟩

private theorem factor_fresh {B u v k : ℝ[X]} (hv : bounded V h)
    (hb : line V 1 B) (hu : u ∈ augment V B) (hw : v ∈ augment V B)
    (hk : k ∈ augment V B) (hi : 3*h < (u*v+k).natDegree) :
    u ∉ V ∧ v ∉ V := by
  have haug := bounded_augment (bounded_mono hv (show h ≤ 2*h by omega)) (hb.one_bound hv)
  have h1 := haug _ hu
  have h2 := haug _ hw
  have h3 := haug _ hk
  have h4 := natDegree_add_le (u*v) k
  have h5 := natDegree_mul_le (p:=u) (q:=v)
  exact ⟨fun z => by have := hv _ z;omega,fun z => by have := hv _ z;omega⟩

theorem line.scaled (hv : bounded V h) (one : (1:ℝ[X])∈V) (run : line V 2 Y)
    (high : 3*h < Y.natDegree) :
    ∃ (r : ℝ) (M N K : ℝ[X]), r ≠ 0 ∧ line V 1 M ∧ N ∈ V ∧ N.coeff 0 = 0 ∧
      K ∈ V ∧ C r*Y = M^2 - N^2 + K := by
  obtain ⟨B,hb,hp⟩ := run.two_last
  obtain ⟨u,v,k,hu,hw,hk,rfl⟩ := hp.first_product
  obtain ⟨ne,ne'⟩ := factor_fresh hv hb hu hw hk high
  obtain ⟨a,ha,s,rfl⟩ := mem_augment.mp hu
  obtain ⟨b,hh,t,rfl⟩ := mem_augment.mp hw
  obtain ⟨c,hc,r,rfl⟩ := mem_augment.mp hk
  have hs : s ≠ 0 := fun H => ne (by simp [H,ha])
  have ht : t ≠ 0 := fun H => ne' (by simp [H,hh])
  let J := C t*a+C s*b
  let D := C t*a-C s*b
  let d := D.coeff 0
  have hJ : J ∈ V := V.add_mem (mul_C_mem t ha) (mul_C_mem s hh)
  have hD : D ∈ V := V.sub_mem (mul_C_mem t ha) (mul_C_mem s hh)
  let M := C (2*s*t)*B + J + C r
  let N := D-C d
  let K := C (4*s*t)*c - C (2*r)*J - C (r^2) - C (2*d)*D + C (d^2)
  have hK : K ∈ V :=
    V.add_mem (V.sub_mem (V.sub_mem (V.sub_mem (mul_C_mem _ hc) (mul_C_mem _ hJ))
      (oldC one _)) (mul_C_mem _ hD)) (oldC one _)
  have hM : line V 1 M := by
    obtain ⟨T,prog,hB⟩ := hb
    exact ⟨T,prog,T.add_mem (T.add_mem (mul_C_mem _ hB) (program_contains prog hJ))
      (program_contains prog (oldC one _))⟩
  refine ⟨4*s*t,M,N,K,by positivity,hM,V.sub_mem hD (oldC one _),?_,hK,?_⟩
  · rw [show N = D-C d from rfl,coeff_sub,coeff_C_zero]
    exact sub_self _
  unfold M N K J D
  simp only [smul_eq_C_mul,map_mul,map_ofNat,map_pow]
  ring

#print axioms line.scaled
end
end MF25.FullOrbit
