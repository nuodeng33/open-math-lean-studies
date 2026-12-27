module

public import StructureCompetition.PencilSelection.Marks

/-!
# Any one member of the product space needs only two extra gates

ONE-DIRECTION-SHARED.md, opening. Both new products may be required
to have monic degree-twelve inputs. This lemma concerns individual
outputs. It does not impose the second prescribed high part.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module
open scoped Polynomial
noncomputable section

variable (P : Prefix)

def twoTwelves (p : ℝ[X]) : Prop :=
  ∃ f ∈ P.U, ∃ g ∈ P.U, ∃ a ∈ P.U, ∃ b ∈ P.U,
    p ∈ augment (augment P.V ((P.T+f)*(P.T+g))) ((P.T+a)*(P.T+b))

theorem twoTwelves_program {p : ℝ[X]} (h : twoTwelves P p) :
    ∃ V, Program P.V 2 V ∧ p ∈ V := by
  obtain ⟨f,hf,g,hg,a,ha,b,hb,he⟩ := h
  exact ⟨_,(Program.start.gate (twelve_input P hf).1 (twelve_input P hg).1).gate
    (old_mem (twelve_input P ha).1) (old_mem (twelve_input P hb).1),he⟩

theorem individual_low (hh : P.h ≠ 0) {A B : ℝ[X]} (ha : A ∈ P.U)
    (hb : B ∈ P.U * P.U) : twoTwelves P (P.T*A+B) := by
  obtain ⟨f,hf,g,hg,he⟩ := U_square_single P hh hb
  let M := (P.T+f)*(P.T+g)
  let N := (P.T+(f+g-A))*(P.T+0)
  let V := augment (augment P.V M) N
  have hx : M ∈ V := old_mem (new_mem _ _)
  have hy : N ∈ V := new_mem _ _
  have hz : B-f*g ∈ V := old_mem (old_mem he)
  refine ⟨f,hf,g,hg,_,P.U.sub_mem (P.U.add_mem hf hg) ha,0,P.U.zero_mem,?_⟩
  rw [show P.T*A+B = M-N+(B-f*g) by unfold M N; ring]
  exact V.add_mem (V.sub_mem hx hy) hz

lemma half_C : (2:ℝ[X])*C (1/2:ℝ) = 1 := by
  rw [← show C (2:ℝ) = (2:ℝ[X]) by rw [map_ofNat],← map_mul]
  norm_num

lemma half_mul (f : ℝ[X]) : (2:ℝ[X])*(C (1/2:ℝ)*f) = f := by
  rw [← mul_assoc,half_C,one_mul]

theorem individual_monic (hh : P.h ≠ 0) {A B : ℝ[X]} (ha : A ∈ P.U)
    (hb : B ∈ P.U * P.U) : twoTwelves P (P.T^2+P.T*A+B) := by
  let L := C (1/2:ℝ)*A
  have hl : L ∈ P.U := mul_C_mem _ ha
  have h2 : 2*L = A := half_mul A
  obtain ⟨f,hf,g,hg,he⟩ :=
    U_square_single P hh ((P.U*P.U).sub_mem hb (mul_mem_mul hl hl))
  let M := (P.T+(L+f))*(P.T+(L+g))
  let N := (P.T+(L-f))*(P.T+(L-g))
  let V := augment (augment P.V M) N
  have hx : M ∈ V := old_mem (new_mem _ _)
  have hy : N ∈ V := new_mem _ _
  have hz : B-L*L-f*g ∈ V := old_mem (old_mem he)
  have hid : C (1/2:ℝ)*(M+N) = P.T^2+P.T*A+L*L+f*g := by
    rw [← h2,show M+N = 2*(P.T^2+P.T*(2*L)+L*L+f*g) by unfold M N; ring,
      ← mul_assoc,mul_comm _ 2,half_C,one_mul]
  refine ⟨_,P.U.add_mem hl hf,_,P.U.add_mem hl hg,
    _,P.U.sub_mem hl hf,_,P.U.sub_mem hl hg,?_⟩
  rw [show P.T^2+P.T*A+B = C (1/2:ℝ)*(M+N)+(B-L*L-f*g) by rw [hid]; ring]
  exact V.add_mem (mul_C_mem _ (V.add_mem hx hy)) hz

theorem twoTwelves_scale {p : ℝ[X]} (h : twoTwelves P p) (a : ℝ) :
    twoTwelves P (C a*p) := by
  obtain ⟨f,hf,g,hg,u,hu,v,hv,he⟩ := h
  exact ⟨f,hf,g,hg,u,hu,v,hv,mul_C_mem _ he⟩

theorem individual (hh : P.h ≠ 0) {p : ℝ[X]} (hp : p ∈ P.V * P.V) :
    twoTwelves P p := by
  obtain ⟨a,A,hA,B,hB,rfl⟩ := V_square_decompose P hp
  by_cases ha : a = 0
  · rw [ha,map_zero,zero_mul,zero_add]
    exact individual_low P hh hA hB
  have he : C a*(P.T^2+P.T*(C a⁻¹*A)+C a⁻¹*B) =
      C a * P.T^2 + P.T * A + B := by
    have hu : C a * C a⁻¹ = (1 : ℝ[X]) := by rw [← map_mul,mul_inv_cancel₀ ha,map_one]
    rw [show C a*(P.T^2+P.T*(C a⁻¹*A)+C a⁻¹*B) =
      C a*P.T^2 + P.T*(C a*C a⁻¹)*A+(C a*C a⁻¹)*B by ring,hu,mul_one,one_mul]
  rw [← he]
  exact twoTwelves_scale P (individual_monic P hh (mul_C_mem _ hA) (mul_C_mem _ hB)) _

theorem plane_square {F G : ℝ[X]} (hf : F ∈ P.V*P.V) (hg : G ∈ P.V*P.V) :
    P.plane F G ≤ P.V*P.V := plane_le P (V_le_V_square P) hf hg

theorem individually_six (hh : P.h ≠ 0) {F G : ℝ[X]} (hf : F ∈ P.V*P.V)
    (hg : G ∈ P.V*P.V) {p : ℝ[X]} (hp : p ∈ P.plane F G) :
    ∃ V, Program initial 6 V ∧ P.V ≤ V ∧ p ∈ V := by
  obtain ⟨V,hV,hx⟩ := twoTwelves_program P (individual P hh (plane_square P hf hg hp))
  exact ⟨V,compose_program (program_V P) hV,program_contains hV,hx⟩

end
end StructureCompetition.PencilSelection
