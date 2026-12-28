module
public import SampleSplit
public import ShellNumerics
@[expose] public section
namespace StructureCompetition.Angular.WeightedCube
open Finset
open scoped BigOperators
abbrev ShellNormal (s : ℕ) := {a : Fin s → ℝ // (∑ i,a i)=0 ∧ ∃i,a i≠0}
noncomputable def shellAccepts {s r : ℕ} (a : ShellNormal s) : Finset (shell s r) :=
  (shell s r).attach.filter fun S => (∑i∈S.val, a.val i)≤0
theorem shellAccepts_card {s r : ℕ} (hr : 0<r) (hrs : 2*r≤s) (a : ShellNormal s) :
    ((shellAccepts (r:=r) a).card:ℝ) ≤ (1-shellDelta s r)*(shell s r).card := by
  classical
  let U:=shell s r
  let f (S : Finset (Fin s)) := ∑i∈S,a.val i
  have hu : (0:ℝ)<U.card := by
    dsimp [U,shell];simp only [card_powersetCard,card_univ,Fintype.card_fin]
    exact Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have h := (shell_depth_both hr hrs a.val a.property.1 a.property.2).1
  have hd := (le_div_iff₀ hu).mp h
  change shellDelta s r*(U.card:ℝ) ≤ (U.filter (fun S => 0 < f S)).card at hd
  have he := U.card_filter_add_card_filter_not (fun S => 0<f S)
  simp only [not_lt] at he
  have he' : ((U.filter (fun S => 0<f S)).card:ℝ) + ((U.filter (fun S => f S≤0)).card:ℝ) = U.card := by exact_mod_cast he
  unfold shellAccepts
  rw [filter_attach (fun S => f S≤0) U,card_map,card_attach]
  change ((U.filter (fun S => f S≤0)).card:ℝ) ≤ (1-shellDelta s r)*U.card
  linarith
/-- A witness indexed by among m sample inequalities and 2s deterministic box
constraints can inspect only the sample rows named in its active-constraint set. -/
def namedRows {m s : ℕ} (q : Finset (Fin m ⊕ (Fin s × Bool))) :
    Finset (Fin m) := univ.filter fun j=>Sum.inl j ∈ q
theorem namedRows_le {m s : ℕ} (q : Finset (Fin m ⊕ (Fin s × Bool))) :
    (namedRows q).card ≤ q.card :=
  card_le_card_of_injOn Sum.inl (fun _ hj => (mem_filter.mp hj).2) Sum.inl_injective.injOn

noncomputable def certAccepts {s r m : ℕ}
    (q : Finset (Fin m ⊕ (Fin s × Bool)))
    (W : (namedRows q → shell s r) → Option (ShellNormal s)) :
    Finset (Fin m → shell s r) :=
  splitEvent (namedRows q) fun x => (W x).elim ∅ (shellAccepts (r:=r))

/-- The product-space probability and union-bound step of (6). Every q in the union
is an actual (s−1)-subset; no independence from its frozen sample rows is presumed.
The separate geometric obligation is to cover every failed hull by such a witness. -/
theorem shell_certificate_union {s r m : ℕ} (hr : 0<r) (hrs : 2*r≤s)
    (W : ∀q : Finset (Fin m ⊕ (Fin s × Bool)), (namedRows q → shell s r) → Option (ShellNormal s)) :
    ((((univ : Finset (Fin m ⊕ (Fin s × Bool))).powersetCard (s-1)).biUnion
        (fun q => certAccepts q (W q))).card:ℝ) / ((shell s r).card:ℝ)^m ≤
      ((m+2*s).choose (s-1):ℝ)*(1-shellDelta s r)^(m-(s-1)) := by
  classical
  let Ω:=shell s r
  let T:=(univ : Finset (Fin m ⊕ (Fin s × Bool))).powersetCard (s-1)
  let b:=1-shellDelta s r
  have hu : 0<Ω.card := by
    dsimp [Ω,shell];simp only [card_powersetCard,card_univ,Fintype.card_fin]
    exact Nat.choose_pos (by omega)
  have hs : (0:ℝ)<s := by exact_mod_cast (show 0<s by omega)
  have hr2 : (2:ℝ)*r≤s := by exact_mod_cast hrs
  have hd : 0≤shellDelta s r := by unfold shellDelta;positivity
  have hb : 0≤b := by dsimp [b,shellDelta];apply sub_nonneg.mpr;apply (div_le_iff₀ (by positivity)).mpr;linarith
  have hb1 : b≤1 := by dsimp [b];linarith
  have h0 : 0<(Ω.card:ℝ)^m := pow_pos (Nat.cast_pos.mpr hu) _
  have hq (q : Finset (Fin m ⊕ (Fin s × Bool))) (hq : q∈T) :
      ((certAccepts q (W q)).card:ℝ) ≤ b^(m-(s-1))*(Ω.card:ℝ)^m := by
    let G (x : namedRows q → Ω) : Finset Ω := (W q x).elim ∅ (shellAccepts (r:=r))
    have hg (x : namedRows q → Ω) : ((G x).card:ℝ) ≤ b * Fintype.card Ω := by
      rw [Fintype.card_coe];dsimp only [G];cases h : W q x with
      | none => simpa using mul_nonneg hb (Nat.cast_nonneg Ω.card)
      | some a => exact shellAccepts_card hr hrs a
    have hh := splitEvent_probability (namedRows q) G b hb (by simpa using hu) hg
    rw [Fintype.card_coe] at hh
    have hle := (namedRows_le q).trans (mem_powersetCard.mp hq).2.le
    have hk : b^(m-(namedRows q).card) ≤ b^(m-(s-1)) :=
      pow_le_pow_of_le_one hb hb1 (Nat.sub_le_sub_left hle _)
    exact (div_le_iff₀ h0).mp (hh.trans hk)
  apply (div_le_iff₀ h0).mpr
  have hsum := card_biUnion_le (s:=T) (t:=fun q=>certAccepts q (W q))
  have hsum' : ((T.biUnion (fun q=>certAccepts q (W q))).card:ℝ) ≤
      ∑ q∈T,((certAccepts q (W q)).card:ℝ) := by exact_mod_cast hsum
  apply hsum'.trans
  calc
    _ ≤ ∑_q∈T, b^(m-(s-1))*(Ω.card:ℝ)^m := sum_le_sum hq
    _ = _ := by simp [T,b,Ω,card_powersetCard,mul_assoc,Nat.mul_comm s 2]
end StructureCompetition.Angular.WeightedCube
