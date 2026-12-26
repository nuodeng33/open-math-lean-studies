module

public import RankCompetition.TR05.GroupDiff

/-!
The derivative of the mixed tensor in ordinary scalar coordinates is
exactly the collection of row relations used for elimination.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset StructureCompetition.RealProjection
open scoped Classical
namespace RankCompetition.TR05.Group


namespace Chart
variable {K Q M R I : Type*} (E : Chart M R) (C : Chart K Q)
  (H : Labels I) (y v : I → M → ℝ) (x z : I → K → ℝ) (m t : I → ℝ)

def tensor (a : M → ℝ) (b : K → ℝ) (l : R) (q : Q) :=
  E.val a l * C.val b q

def touch (y w : M → ℝ) (x u : K → ℝ) (l : R) (q : Q) :=
  E.der y w l * C.val x q + E.val y l * C.der x u q

theorem tensor_line (a b : M → ℝ) (c d : K → ℝ) (l : R) (q : Q) :
    HasDerivAt (fun s : ℝ => E.tensor C (a+s • b) (c+s • d) l q)
      (E.touch C a b c d l q) 0 := by
  simpa only [tensor,touch,zero_smul,add_zero] using
    (E.val_line a b l).fun_mul (C.val_line c d q)

def packet (l : R) (q : Q) :=
  E.touch C (y H.b) (y H.a) (x H.b) (x H.a) l q +
    (m H.b * E.tensor C (y H.b) (x H.b) l q +
    ∑ i ∈ H.s, m i * E.tensor C (y i) (x i) l q)

theorem packet_line (hb : m H.b = 0) (hs : ∀ i ∈ H.s, m i = 1)
    (l : R) (q : Q) :
    HasDerivAt (fun s : ℝ => E.packet C H (y+s • v) (x+s • z) (m+s • t) l q)
      (E.head H y v t l * C.val (x H.b) q +
       E.der (y H.b) (v H.b) l * C.der (x H.b) (x H.a) q +
       (E.der (y H.b) (y H.a) l * C.der (x H.b) (z H.b) q +
        E.val (y H.b) l * (C.der (x H.b) (z H.a) q + C.hess (x H.b) (x H.a) (z H.b) q)) +
       (∑ i ∈ H.s, E.coeff y v t i l * C.val (x i) q) +
       (∑ i ∈ H.s, E.val (y i) l * C.der (x i) (z i) q)) 0 := by
  have ho (i) (hi : i ∈ H.s) :
      HasDerivAt (fun s : ℝ => (m i + s*t i) *
          E.tensor C (y i+s • v i) (x i+s • z i) l q)
        (E.coeff y v t i l * C.val (x i) q + E.val (y i) l * C.der (x i) (z i) q) 0 := by
    have h := (line (m i) (t i)).fun_mul (E.tensor_line C (y i) (v i) (x i) (z i) l q)
    simp only [zero_smul,add_zero,zero_mul,hs i hi,one_mul] at h ⊢
    convert h using 1
    simp only [coeff,Pi.add_apply,Pi.smul_apply,smul_eq_mul,tensor,touch]
    ring
  have h₁ := (E.der_line (y H.b) (y H.a) (v H.b) (v H.a) l).fun_mul
    (C.val_line (x H.b) (z H.b) q)
  have h₂ := (E.val_line (y H.b) (v H.b) l).fun_mul
    (C.der_line (x H.b) (x H.a) (z H.b) (z H.a) q)
  have h₃ := (line (m H.b) (t H.b)).fun_mul
    (E.tensor_line C (y H.b) (v H.b) (x H.b) (z H.b) l q)
  have h₄ := HasDerivAt.fun_sum (u:=H.s)
    (A:=fun i (s : ℝ) => (m i + s*t i) * E.tensor C (y i+s • v i) (x i+s • z i) l q)
    (A':=fun i => E.coeff y v t i l * C.val (x i) q + E.val (y i) l * C.der (x i) (z i) q)
    ho
  have h := (h₁.fun_add h₂).fun_add (h₃.fun_add h₄)
  simp only [zero_smul,add_zero,zero_mul,hb,Finset.sum_add_distrib] at h
  convert h using 1
  · simp only [packet,Pi.add_apply,Pi.smul_apply,smul_eq_mul,touch,hb,zero_add]
  simp only [head,Pi.add_apply,Pi.smul_apply,smul_eq_mul,tensor]
  ring

theorem silent (hb : m H.b = 0) (hs : ∀ i ∈ H.s, m i = 1)
    (h : ∀ l q, HasDerivAt
      (fun s : ℝ => E.packet C H (y+s • v) (x+s • z) (m+s • t) l q) 0 0) :
    E.Silent C H y v x z t := by
  intro l
  unfold Relation
  ext q
  simpa only [Pi.add_apply,Pi.zero_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply]
    using (E.packet_line C H y v x z m t hb hs l q).unique (h l q)

end Chart
end RankCompetition.TR05.Group
