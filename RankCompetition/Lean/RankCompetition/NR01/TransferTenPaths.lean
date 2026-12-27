module

public import RankCompetition.NR01.TransferTenCapacity

/-! Read the numerical checks as a proof by induction on the
canonical order. A prefix need only be represented at one
position in its layer. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset RankCompetition.NR01.Gale.Bits
open scoped Classical
namespace RankCompetition.NR01.Odd.Ten.Fast

open CapGeometry Peel
open RankCompetition.NR01.Odd.Nine

variable {p i k : ℕ} {A B X : Atom} {S : Finset Ix} {a : Ix}
  {v : Atom → ℕ} {f : ℕ → Layer}

lemma family_add (p : ℕ) (a : Ix) (S : Finset Ix) :
    family p (insert a S) = insert (maskCell p a) (family p S) := image_insert _ _ _

lemma family_inj (h : Board p) : Function.Injective (family p) := image_injective h.inj

lemma family_card (h : Board p) (S : Finset Ix) : (family p S).card = S.card :=
  card_image_of_injective _ h.inj

lemma key_exists (h : Board p) : ∃ v, Key p v := by
  refine ⟨fun X => (Function.invFun (maskCell p) X).val,fun j => ?_⟩
  exact congrArg Fin.val (Function.leftInverse_invFun h.inj _)

lemma singleton_first (a : Ix) : Has singletons (code ({a} : Finset Ix)) := by
  have h : ids.all (fun i => get 32 singletons.word i == 2^i) = true := by decide +kernel
  have he := beq_iff_eq.mp (List.all_eq_true.mp h _ (all_ids a))
  refine ⟨a.val,a.isLt,?_⟩
  rw [show ({a} : Finset Ix) = insert a ∅ by rfl,code_insert,code_empty,Nat.or_zero]
  exact he

lemma Verified.extend (h : Verified p f) (hk : 1 ≤ k) (hk' : k ≤ 9)
    (ha : At p (f k) i S) (hr : onBit (ready (fields p) (f k) k a.val) i) :
    Has (f (k+1)) (code (insert a S)) := by
  have he := List.all_eq_true.mp (h.step k hk hk') _ (all_ids a)
  have hw := link_next he a.isLt ha.bound hr
  rw [ha.read,Nat.or_comm,← code_insert] at hw
  exact hw

theorem Verified.peeling (h : Verified p f) (hp : Board p) (hv : Key p v)
    {C : NineSets} (hc : Canonical v C) (he : C.Nonempty)
    (hs : C ⊆ family p univ) (hk : Capacity C) :
    ∃ S : Finset Ix, C = family p S ∧ Has (f C.card) (code S) := by
  induction hc with
  | empty => exact False.elim (not_nonempty_empty he)
  | @add C X D hfresh hn hb hd hl ih =>
    have sub : C ⊆ family p univ := (subset_insert _ _).trans hs
    have hsimple := hp.uniform.sub sub
    have htop := hp.uniform.sub hs
    have hbefore := sound (canon_narrow hfresh hsimple) hsimple
    have hnow := sound (Narrow.add (canon_narrow hfresh hsimple)
      (htop.1 _ (mem_insert_self _ _)) hn hb hd) htop
    obtain ⟨a,_,rfl⟩ := mem_image.mp (hs (mem_insert_self _ _))
    rcases C.eq_empty_or_nonempty with rfl|hC
    · refine ⟨{a},?_,?_⟩
      · simp [family]
      rw [show (insert (maskCell p a) (∅ : NineSets)).card = 1 by simp,h.seed]
      exact singleton_first a
    have hpref := previous hk hn hb (hp.complete a) hC hd
    obtain ⟨S,rfl,i,hi,hw⟩ := ih hC sub hpref
    have ha : At p (f (family p S).card) i S := ⟨hp,hi,hw⟩
    have hr := ha.extend hv hn hC hbefore hnow hl hb hd hk
    have hlow : 1 ≤ (family p S).card := card_pos.mpr hC
    have hhigh : (family p S).card ≤ 9 := by
      simp only [Capacity,card_insert_of_notMem hn] at hk
      omega
    refine ⟨insert a S,(family_add p a S).symm,?_⟩
    rw [card_insert_of_notMem hn]
    exact h.extend hlow hhigh ha hr

theorem Verified.reach (h : Verified p f) (hp : Board p)
    (hn : Narrow (family p S)) (he : S.Nonempty) (hk : Capacity (family p S)) :
    ∃ i, At p (f S.card) i S := by
  obtain ⟨v,hv⟩ := key_exists hp
  have hl : (family p S).card ≤ 10 := hk.2.1
  obtain ⟨T,hT,ht⟩ := h.peeling hp hv (canonical v (sound hn (hp.sub S)) hl)
    (he.image _) (image_mono _ (subset_univ _)) hk
  have eq := family_inj hp hT
  subst T
  rw [family_card hp] at ht
  obtain ⟨i,hi,hw⟩ := ht
  exact ⟨i,hp,hi,hw⟩
end RankCompetition.NR01.Odd.Ten.Fast
