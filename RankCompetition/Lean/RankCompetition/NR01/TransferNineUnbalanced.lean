module

public import RankCompetition.NR01.TransferNineProject
public import RankCompetition.NR01.TransferNineRoster

/-! Without pair coverage the sign pattern can be unbalanced.
All sign patterns still give one of twelve lists of triples,
including three lists too short to suffice. -/

@[expose] public section
set_option autoImplicit false
open Finset

namespace RankCompetition.NR01.Odd.Nine

def possibilities : ℕ → List ℕ
  | 0 => []
  | 2 => [7,11,19,35,67,131]
  | 4 => [13,21,37,69,133,14,22,38,70,134]
  | 8 => [25,41,73,137,26,42,74,138,28,44,76,140]
  | 10 => [7,19,35,67,131,25,41,73,137,14,28,44,76,140]
  | 12 => [21,37,69,133,25,41,73,137,22,38,70,134,26,42,74,138]
  | 18 => [7,11,35,67,131,49,81,145,22,26,52,84,148,56,88,152]
  | 20 => [13,37,69,133,49,81,145,14,38,70,134,50,82,146,28,56,88,152]
  | 24 => [41,73,137,49,81,145,42,74,138,50,82,146,44,76,140,52,84,148]
  | 36 => [13,21,69,133,97,161,14,22,70,134,98,162,44,52,104,168,112,176]
  | 42 => [7,19,67,131,25,73,137,97,161,14,38,50,28,76,140,100,164,56,112,176]
  | 44 => [21,69,133,25,73,137,97,161,22,70,134,26,74,138,98,162,52,56,112,176]
  | _ => []

def candidates : List ℕ := [0,2,4,8,10,12,18,20,24,36,42,44]

def placement (s : ℕ) : ℕ :=
  let a := min s (255-s)
  let table : List (List ℕ) := [
  [16434824,14038087,49989256,11641406,83543688,41086474,74640906,9245173,150652552,81146951,184206984,43479123,217761416,77033555,144142419,6852524],
  [134560119,148255815,318424712,78750270,351979144,180060828,314278556,45843100,419088008,213615260,347832988,79397532,407141731,146506396,138706275,4488547],
  [67451255,136956856,307125697,145859134,620414600,316027975,613224949,76354037,335886711,349582407,721077896,182195429,754632328,316413157,308842412,47977701],
  [201668983,416691271,745050028,215749861,738539895,349967589,606333722,81532133,411898357,405007130,337898266,148640997,206462401,136571674,69462810,2353946],
  [33896823,69847992,170126106,139353537,304343834,309521930,343076362,143462901,302332279,618017863,706997018,313631294,749838910,610832300,342396844,73961388],
  [168114551,338283448,711495596,347185726,704985463,719365934,707382200,182495022,344789493,745729546,712175114,316712750,340680129,306478435,170511288,48277294],
  [71597411,205815139,340032867,414294590,608468323,742686051,750486172,216049454,311235061,740251857,716931740,350267182,615621182,606034129,304729016,81831726],
  [141070252,409505708,345469011,404707537,311914579,337598673,304044241,148940590,141749770,208858634,175304202,136272081,72244673,69163217,36293560,2054353]]
  (table[a/16]?.getD [])[a%16]?.getD 0

def triangular (a r m : ℕ) : Bool :=
  (List.range 8).all fun k => (List.range k).all fun j => (List.range j).all fun i =>
    (a.testBit i == a.testBit j) || (a.testBit j == a.testBit k) ||
      let f := fun t => 2^(((r >>> (3*t))%8))
      (fields (possibilities m)).testBit (5*(f i ||| f j ||| f k))

def correct (a : ℕ) : Bool :=
  let w := placement a
  let m := w >>> 24
  candidates.contains m && decide (∀ i j, permute w i = permute w j → i = j) && triangular a w m

theorem approved (i : ℕ) (hi : i < 256) : correct i = true := by
  have h : (List.range 256).all correct = true := by decide +kernel
  exact List.all_eq_true.mp h _ (List.mem_range.mpr hi)

theorem recognize (s : Fin 8 → Bool) :
    ∃ m ∈ candidates, ∃ p : Equiv.Perm (Fin 8), ∀ i j k, i < j → j < k →
      s i ≠ s j → s j ≠ s k → triple p i j k ∈ possibilities m := by
  obtain ⟨a,ha,rfl⟩ := bits_complete s
  have ht := approved a ha
  let w := placement a
  let m := w >>> 24
  simp only [correct,Bool.and_eq_true,List.contains_iff_mem,decide_eq_true_eq] at ht
  obtain ⟨⟨hm,hp⟩,hh⟩ := ht
  let p : Equiv.Perm (Fin 8) := Equiv.ofBijective (permute w) (Finite.injective_iff_bijective.mp hp)
  refine ⟨m,hm,p,fun i j k hij hjk hi hj => ?_⟩
  have hx := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hh _
    (List.mem_range.mpr k.isLt)) _ (List.mem_range.mpr hjk)) _ (List.mem_range.mpr hij)
  change a.testBit i.val ≠ a.testBit j.val at hi
  change a.testBit j.val ≠ a.testBit k.val at hj
  rw [← fields_test]
  simp only [Bool.or_eq_true,beq_iff_eq] at hx
  exact hx.resolve_left (not_or.mpr ⟨hi,hj⟩)

end RankCompetition.NR01.Odd.Nine
