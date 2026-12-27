module

public import RankCompetition.NR01.GaleTenIntervals

/-!
# Angles and order without a parity hypothesis
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Ten

open Slice Gon

namespace Scene

variable {n : ℕ} [NeZero n] (C : Scene n) {x y : C.Pt} {i j k : Label}

variable {P : C.Cell} {l : Label} {a b : Fin n} {z w : Ambient}

open scoped ComplexConjugate

theorem ratio (h : C.Ready P) (hi : i ∈ P.L) (hj : j ∈ P.L) (hk : k ∈ P.T)
    (hw : C.Axis P k w) (ha : C.Emits P i k a) (hb : C.Emits P j k b) :
    ∃ r s : ℝ, 0 < r ∧ 0 < s ∧ 0 ≤ 1 - r * C.p.mass w ∧ 0 ≤ 1 - s * C.p.mass w ∧
      root b - (1 - s * C.p.mass w) • root (C.src P j) =
        (s/r) • (root a - (1 - r * C.p.mass w) • root (C.src P i)) ∧
      1 - score (root b) (root a) = (1-r*C.p.mass w)*(1-s*C.p.mass w) *
        (1 - score (root (C.src P j)) (root (C.src P i))) := by
  obtain ⟨r,hr,hu,he⟩ := C.projected h hi hk hw ha
  obtain ⟨s,hs,hv,hf⟩ := C.projected h hj hk hw hb
  have eq : root b - (1-s*C.p.mass w) • root (C.src P j) =
      (s/r) • (root a - (1-r*C.p.mass w) • root (C.src P i)) := by
    rw [he,hf,add_sub_cancel_left,add_sub_cancel_left,smul_smul,div_mul_cancel₀ _ hr.ne']
  refine ⟨r,s,hr,hs,hu,hv,eq,chord_relation (NeZero.pos n)
    (is_root _) (is_root _) (is_root _) (is_root _) (div_pos hs hr) ?_ eq⟩
  rw [sub_sub_cancel,sub_sub_cancel,← mul_assoc,div_mul_cancel₀ _ hr.ne']

theorem step_eq (hn : 3 ≤ n) (ha : nextTo a b) :
    score (root b) (root a) = Real.cos (2*theta n) := by
  rcases ha with e|e
  · rw [e,Cubic.step,side_score (by omega : 0 < n) (is_root _)]
  rw [score_rev,e,Cubic.step,side_score (by omega : 0 < n) (is_root _)]

theorem expansion (h : C.Ready P) (hi : i ∈ P.L) (hj : j ∈ P.L) (hk : k ∈ P.T)
    (hw : C.Axis P k w) (ha : C.Emits P i k a) (hb : C.Emits P j k b)
    (hne : a ≠ b) (hs : nextTo (C.src P i) (C.src P j)) : C.p.mass w ≤ 0 := by
  obtain ⟨r,s,hr,ht,hu,hv,_,he⟩ := C.ratio h hi hj hk hw ha hb
  rw [step_eq C.three hs] at he
  have hl := chord_score C.three (is_root b) (is_root a) ((root_inj _).ne hne.symm)
  by_contra! hh
  have h₁ : 1 - r*C.p.mass w < 1 := sub_lt_self _ (mul_pos hr hh)
  have h₂ : 1 - s*C.p.mass w < 1 := sub_lt_self _ (mul_pos ht hh)
  have lt : (1 - r*C.p.mass w)*(1 - s*C.p.mass w) < 1 :=
    (mul_le_of_le_one_right hu h₂.le).trans_lt h₁
  have h3 := mul_lt_of_lt_one_left (sub_pos.mpr (step_lt C.three)) lt
  linarith only [h3,hl,he]

theorem reverse_inward (h : C.Ready P) (hi : i ∈ P.L) (hj : j ∈ P.L) (hk : k ∈ P.T)
    (hw : C.Axis P k w) (hm : C.p.mass w ≤ 0) (ha : C.Emits P i k a)
    (hv : C.out P j k ∈ C.marked) :
    score (root (C.src P j)) (root a) < score (root (C.src P j)) (root (C.src P i)) := by
  have hn : C.src P j ≠ C.dst P j k := fun e => C.outside h hj hk hv (e ▸ C.inside hj)
  obtain ⟨r,s,hr,ht,_,_,he,_⟩ := C.ratio h hi hj hk hw ha (C.launch h hj hk hv)
  refine directed C.three (is_root _) (is_root _) (is_root _) ((root_inj _).ne hn)
    (div_pos ht hr) (by linarith only [mul_nonpos_of_nonneg_of_nonpos ht.le hm]) ?_ he
  rw [sub_sub_cancel,sub_sub_cancel,← mul_assoc,div_mul_cancel₀ _ hr.ne']

theorem no_same (h : C.Ready P) (hi : i ∈ P.L) (hj : j ∈ P.L) (hk : k ∈ P.T)
    (hw : C.Axis P k w) (ha : C.Emits P i k a) (hb : C.Emits P j k a)
    (hl : l ∈ P.L) (hc : C.Emits P l k b) (hne : a ≠ b) (hij : i ≠ j) : False := by
  have pos (r : Label) :
      ∀ t : ℝ, 0 < t → 1 - t*C.p.mass w = 0 →
        root a = (1-t*C.p.mass w) • root (C.src P r) + t • C.p.project w → False := by
    intro t ht' ht0 he
    obtain ⟨s,hs,_,hf⟩ := C.projected h hl hk hw hc
    have eq : root b - (1-s*C.p.mass w) • root (C.src P l) =
        (s/t) • (root a - (1-t*C.p.mass w) • root (C.src P r)) := by
      rw [he,hf,add_sub_cancel_left,add_sub_cancel_left,smul_smul,div_mul_cancel₀ _ ht'.ne']
    have he' := chord_relation (NeZero.pos n) (is_root _) (is_root _) (is_root _) (is_root _)
      (div_pos hs ht') (by rw [sub_sub_cancel,sub_sub_cancel,← mul_assoc,
        div_mul_cancel₀ _ ht'.ne']) eq
    rw [ht0,zero_mul,zero_mul] at he'
    exact ((chord_score C.three (is_root b) (is_root a) ((root_inj _).ne hne.symm)).trans_lt
      (step_lt C.three)).ne ((sub_eq_zero.mp he').symm)
  obtain ⟨r,hr,_,he⟩ := C.projected h hi hk hw ha
  obtain ⟨s,hs,_,hf⟩ := C.projected h hj hk hw hb
  have eq : root a - (1-s*C.p.mass w) • root (C.src P j) =
      (s/r) • (root a - (1-r*C.p.mass w) • root (C.src P i)) := by
    rw [show root a - (1-s*C.p.mass w) • root (C.src P j) = s • C.p.project w from
      by rw [hf,add_sub_cancel_left],he,add_sub_cancel_left,smul_smul,div_mul_cancel₀ _ hr.ne']
  have hg := chord_relation (NeZero.pos n) (is_root _) (is_root _) (is_root _) (is_root _)
    (div_pos hs hr) (by rw [sub_sub_cancel,sub_sub_cancel,← mul_assoc,div_mul_cancel₀ _ hr.ne']) eq
  rw [self_score (NeZero.pos n) (is_root a),sub_self] at hg
  have hl' := (chord_score C.three (is_root (C.src P j)) (is_root (C.src P i))
    ((root_inj _).ne (C.src_ne h hj hi hij.symm))).trans_lt (step_lt C.three)
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hg.symm).resolve_right (sub_pos.mpr hl').ne') with hu|hu
  · exact pos i r hr hu he
  exact pos j s hs hu hf

end Scene

end RankCompetition.NR01.Odd.Ten

namespace RankCompetition.NR01.Odd.Ten

open Slice Gon

namespace Scene

variable {n : ℕ} [NeZero n] (C : Scene n) {x y : C.Pt} {i j k : Label}

variable {P : C.Cell} {l : Label} {a b : Fin n} {z w : Ambient}

open scoped ComplexConjugate

theorem axis_pencil (h : C.Ready P) (hi : i ∈ P.L) (hk : k ∈ P.T)
    (hw : C.Axis P k w) (ha : C.Emits P i k a) :
    C.p.project w + conj (C.p.project w) * (root (C.src P i) * root a) =
      (C.p.mass w : ℂ) * (root (C.src P i) + root a) := by
  obtain ⟨r,hr,_,he⟩ := C.projected h hi hk hw ha
  let x := root (C.src P i)
  let y := root a
  let z := C.p.project w
  let t := C.p.mass w
  have hx := unit_conj (NeZero.pos n) (is_root (C.src P i))
  have hy := unit_conj (NeZero.pos n) (is_root a)
  have hp : (r : ℂ) * z = y - (1 - r*t) * x := by
    rw [Complex.real_smul,Complex.real_smul] at he
    push_cast at he
    exact eq_sub_iff_add_eq'.mpr he.symm
  have hq : (r : ℂ) * conj z = conj y - (1 - r*t) * conj x := by
    simpa only [map_mul,map_sub,map_one,Complex.conj_ofReal] using congrArg conj hp
  change z + conj z * (x*y) = (t : ℂ) * (x+y)
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne')
  rw [mul_add,← mul_assoc _ (conj z),hp,hq]
  change x * conj x = 1 at hx
  change y * conj y = 1 at hy
  linear_combination x * hy - (1-(r:ℂ)*t) * y * hx

theorem det_three (h : C.Ready P) (hi : i ∈ P.L) (hj : j ∈ P.L)
    (hl : l ∈ P.L) (hk : k ∈ P.T)
    (ha : C.Emits P i k a) (hb : C.Emits P j k b) {d : Fin n}
    (hd : C.Emits P l k d) (hne : C.src P i ≠ a) :
    chordDet (root (C.src P i)) (root a) (root (C.src P j)) (root b)
      (root (C.src P l)) (root d) = 0 := by
  obtain ⟨w,hw⟩ := C.axis h hk
  have hu := C.axis_pencil h hi hk hw ha
  have hv := C.axis_pencil h hj hk hw hb
  have hq := C.axis_pencil h hl hk hw hd
  let R := (C.p.mass w : ℂ)
  let z := C.p.project w
  let x := root (C.src P i) * root a
  let y := root (C.src P j) * root b
  let w' := root (C.src P l) * root d
  let X := root (C.src P i) + root a
  let Y := root (C.src P j) + root b
  let Z := root (C.src P l) + root d
  change z + conj z * x = R * X at hu
  change z + conj z * y = R * Y at hv
  change z + conj z * w' = R * Z at hq
  change (Y-X) * (w'-x) - (Z-X) * (y-x) = 0
  by_cases e : R = 0
  · have hz : z ≠ 0 := by
      intro he
      obtain ⟨_,_,ht⟩ := C.displace h hi hk hw ha (Complex.ofReal_eq_zero.mp e)
      change C.p.project w = 0 at he
      rw [he,smul_zero,sub_eq_zero] at ht
      exact hne (root_inj _ ht.symm)
    rw [e] at hu hv hq
    have eq1 : y = x := mul_left_cancel₀ ((map_ne_zero _).mpr hz)
      (by linear_combination hv - hu)
    have eq2 : w' = x := mul_left_cancel₀ ((map_ne_zero _).mpr hz)
      (by linear_combination hq - hu)
    rw [eq1,eq2]
    ring
  apply mul_left_cancel₀ e
  linear_combination (w'-y) * hu + (x-w') * hv + (y-x) * hq

end Scene

end RankCompetition.NR01.Odd.Ten

namespace RankCompetition.NR01.Odd.Ten

open Slice Gon

namespace Scene

variable {n : ℕ} [NeZero n] (C : Scene n) {x y : C.Pt} {i j k : Label}

variable {P : C.Cell} {l : Label} {a b : Fin n} {z w : Ambient}

open RankCompetition.NR01.Transfer

def aligned (u v a b : Fin n) : Prop :=
  (Around u v a ↔ Around u v b) ∧ (Around u a v ↔ Around u a b)

omit [NeZero n] in
theorem area_iff (hn : 3 ≤ n) {d : Fin n} (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
    Around a b d ↔ 0 < areaForm a b (root d - root a) := by
  refine ⟨area_pos hn,fun h => ?_⟩
  exact (around_cases hab had hbd).resolve_right (fun he => (area_neg hn he).not_ge h.le)

omit [NeZero n] in
theorem signed_ratio (hn : 3 ≤ n) {d e : Fin n}
    (ha : a ≠ b) (hd : a ≠ d) (he : a ≠ e) (hbd : b ≠ d) (hbe : b ≠ e)
    {t s : ℝ} (ht : 0 < t) (hs : 0 < s)
    (eq : t * areaForm a b (root d - root a) = s * areaForm a b (root e - root a)) :
    Around a b d ↔ Around a b e := by
  rw [area_iff hn ha hd hbd,area_iff hn ha he hbe,
    ← mul_pos_iff_of_pos_left ht,eq,mul_pos_iff_of_pos_left hs]

theorem axis_order (h : C.Ready P) (hi : i ∈ P.L) (hj : j ∈ P.L) (hk : k ∈ P.T)
    (ha : C.Emits P i k a) (hb : C.Emits P j k b) (hne : i ≠ j)
    (hua : a ∉ C.indices P) (hub : b ∉ C.indices P) (hab : a ≠ b) :
    aligned (C.src P i) (C.src P j) a b := by
  obtain ⟨w,hw⟩ := C.axis h hk
  obtain ⟨r,s,hr,hs,_,hβ,he,hm⟩ := C.ratio h hi hj hk hw ha hb
  have hh : 0 < 1-s*C.p.mass w := by
    apply hβ.lt_of_ne
    intro e
    rw [← e,mul_zero,zero_mul] at hm
    exact ((chord_score C.three (is_root b) (is_root a) ((root_inj _).ne hab.symm)).trans_lt
      (step_lt C.three)).ne ((sub_eq_zero.mp hm).symm)
  have hi' : C.src P i ≠ a := fun e => hua (e ▸ C.inside hi)
  have hj' : C.src P j ≠ a := fun e => hua (e ▸ C.inside hj)
  have hi'' : C.src P i ≠ b := fun e => hub (e ▸ C.inside hi)
  have hj'' : C.src P j ≠ b := fun e => hub (e ▸ C.inside hj)
  have hij := C.src_ne h hi hj hne
  have hq (f : ℂ →ₗ[ℝ] ℝ) :
      s * f (root a - root (C.src P i)) +
        r*(1-s*C.p.mass w) * f (root (C.src P j) - root (C.src P i)) =
        r * f (root b - root (C.src P i)) := by
    have h' := congrArg f he
    simp only [map_sub,map_smul,smul_eq_mul] at h' ⊢
    field_simp at h'
    linear_combination -h'
  have hself (u : Fin n) : areaForm (C.src P i) u (root u - root (C.src P i)) = 0 := by
    rw [area_eq]
    unfold orient
    ring
  constructor
  · apply signed_ratio C.three hij hi' hi'' hj' hj'' hs hr
    simpa only [hself,mul_zero,add_zero] using hq (areaForm (C.src P i) (C.src P j))
  apply signed_ratio C.three hi' hij hi'' hj'.symm hab (mul_pos hr hh) hr
  simpa only [hself,mul_zero,zero_add] using hq (areaForm (C.src P i) a)

end Scene

end RankCompetition.NR01.Odd.Ten
