module

public import MAISDecayTabloid
public import MAISDecayConclusions

@[expose] public section

/-! Identify the five-dimensional character by the orbit span of the
column-antisymmetric (3,2) tabloid, without assuming a character table. -/
namespace MAIS.CosetSelection
noncomputable section
open MAIS.Decay CategoryTheory LinearMap

private theorem simple_total (V : FDRep ℂ S5) [Simple V] (U : Submodule ℂ V)
    (hc : ∀ a : S5, ∀ x ∈ U, V.ρ a x ∈ U) (v : V) (hv : v ≠ 0) (hm : v ∈ U) :
    ∀ w : V, w ∈ U := by
  let ρ : Representation ℂ S5 U := {
    toFun := fun a => (V.ρ a).restrict (hc a)
    map_one' := by ext; simp
    map_mul' := by intro a b; ext; simp }
  let i : FDRep.of ρ ⟶ V := ⟨FGModuleCat.ofHom U.subtype,fun a => by rfl⟩
  haveI mi : Mono i := by
    constructor
    intro Z f g h
    apply Action.Hom.ext
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    exact DFunLike.congr_fun (congrArg (fun e => e.hom.hom.hom) h) z
  have hn : i ≠ 0 := by
    intro h
    apply hv
    exact DFunLike.congr_fun (congrArg (fun e => e.hom.hom.hom) h) (⟨v,hm⟩ : U)
  haveI : IsIso i := (Simple.mono_isIso_iff_nonzero i).mpr hn
  intro w
  have hw : ((inv i).hom.hom.hom w : U).val = w :=
    DFunLike.congr_fun (congrArg (fun e => e.hom.hom.hom) (IsIso.inv_hom_id i)) w
  exact hw ▸ ((inv i).hom.hom.hom w : U).property

def tabloidKernel := LinearMap.ker incidence

theorem stable_kernel (a : S5) (x : Tab) (hx : x ∈ tabloidKernel) :
    onFunctions TwoSet a x ∈ tabloidKernel := by
  change incidence x = 0 at hx
  change incidence _ = 0
  rw [incidence_equivariant,hx,map_zero]

def kernelAction : Representation ℂ S5 tabloidKernel where
  toFun a := (onFunctions TwoSet a).restrict (stable_kernel a)
  map_one' := by ext; simp
  map_mul' := by intro a b; ext; simp

theorem kernel_char :
    (FDRep.of kernelAction).character = pairResidual := by
  let K := tabloidKernel
  let B : Tab →ₗ[ℂ] Tab := LinearMap.id - liftPoints ∘ₗ incidence
  let p : Tab →ₗ[ℂ] K := B.codRestrict K (fun x => by
    change incidence (x - liftPoints (incidence x)) = 0
    rw [map_sub,retract_points,sub_self])
  funext a
  let A := onFunctions TwoSet a
  change LinearMap.trace ℂ K (kernelAction a) =
    LinearMap.trace ℂ Tab A - LinearMap.trace ℂ Pts (onFunctions (Fin 5) a)
  have hr : kernelAction a = p ∘ₗ (A ∘ₗ K.subtype) := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change A x = A x - liftPoints (incidence (A x))
    have he : incidence (A x) = 0 := stable_kernel a x x.property
    rw [he,map_zero,sub_zero]
  have h₁ : (A ∘ₗ K.subtype) ∘ₗ p = A - (A ∘ₗ liftPoints) ∘ₗ incidence := by
    apply LinearMap.ext
    intro x
    exact map_sub A x (liftPoints (incidence x))
  have h₂ : incidence ∘ₗ (A ∘ₗ liftPoints) = onFunctions (Fin 5) a := by
    apply LinearMap.ext
    intro x
    change incidence (onFunctions TwoSet a (liftPoints x)) = _
    rw [incidence_equivariant,retract_points]
  rw [hr,trace_comp_comm',h₁,map_sub,trace_comp_comm' incidence,h₂]

/-- A tableau of shape (3,2) is a relabelling of the seed with columns
(0,1), (2,3), (4). Hence its polytabloids are this full S5 orbit. -/
def specht32 := Submodule.span ℂ (Set.range fun a : S5 => onFunctions TwoSet a alternating32)

theorem specht_stable (a : S5) (w : Tab) (hw : w ∈ specht32) :
    onFunctions TwoSet a w ∈ specht32 := by
  suffices specht32 ≤ specht32.comap (onFunctions TwoSet a) from this hw
  apply Submodule.span_le.mpr
  rintro _ ⟨b,rfl⟩
  apply Submodule.subset_span
  exact ⟨a*b,by dsimp only; rw [map_mul]; rfl⟩


theorem specht32_eq_kernel : specht32 = tabloidKernel := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    exact stable_kernel a _ alternating_kernel
  haveI hs : Simple (FDRep.of kernelAction) := by
    apply norm_one_simple
    rw [kernel_char]
    obtain ⟨_,_,hpp,hqp,hqq⟩ := fixed_pairs
    unfold pairResidual
    rw [pairing_left,pairing_right,pairing_right,pairing_symm pointChar pairChar,hqp,hqq,hpp]
    norm_num
  let U : Submodule ℂ tabloidKernel := specht32.comap tabloidKernel.subtype
  let v : tabloidKernel := ⟨alternating32,alternating_kernel⟩
  have hn : v ≠ 0 := fun h => alternating_nonzero (congrArg Subtype.val h)
  have hv : alternating32 ∈ specht32 := Submodule.subset_span ⟨1,by dsimp only; rw [map_one]; rfl⟩
  have hc (a : S5) (x : tabloidKernel) (hx : x ∈ U) :
      kernelAction a x ∈ U := specht_stable a x.val hx
  intro x hx
  exact simple_total (FDRep.of kernelAction) U hc v hn hv (⟨x,hx⟩ : tabloidKernel)

def spechtAction : Representation ℂ S5 specht32 where
  toFun a := (onFunctions TwoSet a).restrict (specht_stable a)
  map_one' := by ext; simp
  map_mul' := by intro a b; ext; simp

theorem specht_character : (FDRep.of spechtAction).character = pairResidual := by
  rw [← kernel_char]
  suffices ∀ (K : Submodule ℂ Tab) (h : ∀ a : S5, ∀ x ∈ K, onFunctions TwoSet a x ∈ K),
      K = tabloidKernel → ∀ a, LinearMap.trace ℂ K ((onFunctions TwoSet a).restrict (h a)) =
        LinearMap.trace ℂ tabloidKernel (kernelAction a) by
    exact funext (this specht32 specht_stable specht32_eq_kernel)
  rintro K h rfl a
  rfl

/-- Theorem 5 including the Specht-module name. -/
theorem group_decay_selection_s5 {ε : ℝ} (hε : 0 < ε) (he : ε ≤ 1/20) :
    (0 < κ₁ ∧ κ₁ < 1/4) ∧ (0 < κ₂ ∧ κ₂ < 1/4) ∧
    (∃ t : ℝ, Real.log (9/5) < t ∧ t < Real.log 2 ∧
      SelectionRow ε (rowRate κ₁) (cellsOne t) {standard} True (accurate (2*t))) ∧
    SelectionRow ε (rowRate κ₁) cellsTwo {standard,signs} True (accurate (Real.log 2)) ∧
    SelectionRow ε (rowRate κ₂) cellsThree {standard,signs} False (tied 12 (147/2000)) ∧
    SelectionRow ε (rowRate κ₂) cellsFour {standard,signs,(FDRep.of spechtAction).character} False (tied 6 (343/3000)) := by
  rw [specht_character]
  exact group_decay_four_basins hε he

#print axioms group_decay_selection_s5
#print axioms specht32_eq_kernel
#print axioms specht_character
end
end MAIS.CosetSelection
