module

public import NashWilliams.Book

@[expose] public section

open Matroid Set Cardinal
namespace NW
universe u
variable {α ι : Type u} {M N : Matroid α} {X : ι → Set α} {a : ι → Packet α}
  {G : Set ι} {κ : Cardinal.{u}} {U : Set α} {j : α} {s : Book ι α}

/-- New region first on the difference, then use the single selection
from overlay on the old regions. -/
lemma Secure.enlarge (h : Secure M N κ U a G j s) (r : Reserve M N κ U X a G)
    {b : ι} (hb : b ∈ G) (ha : s.A ⊆ X b) {J F : Set α} (hi : (onto N (a b).R).Indep J)
    (hj : ∀ A, (a b).sample ⊆ A → (a b).B ∩ A ⊆ M.closure (s.K ∪ (J ∩ A)) ∧
      ∀ K', s.K ∪ (J ∩ A) ⊆ K' → (M ／ K').rk F < (M ／ s.K).rk F) :
    ∃ t, Secure M N κ U a G j t ∧ Follows s t ∧ (M ／ t.K).rk F < (M ／ s.K).rk F := by
  let I := insert b s.I
  let R := (a b).R
  let Y := areas a s.I
  have hb' := r.active b hb
  have hG : I ⊆ G := insert_subset hb h.chosen
  have hI : #I < κ := by
    unfold I
    rw [← singleton_union]
    exact small_union r.unc
      ((le_aleph0_iff_set_countable.2 (countable_singleton _)).trans_lt r.unc) h.num
  obtain ⟨A,haA,hA,hU,hclosed⟩ := close_many (a := a) r.unc hI
    (small_union r.unc h.size hb'.small) (union_subset h.inside hb'.inside)
    (fun _ h' ↦ (r.active _ (hG h')).sound.count)
    (fun _ h' ↦ (r.active _ (hG h')).closed)
  have hAA := subset_union_left.trans haA
  have hsA := subset_union_right.trans haA
  have hs := fun i hi ↦ (r.active i (h.chosen hi)).sound
  have hy : Y ⊆ N.E := areas_ground hs
  have hr : R ⊆ N.E := hb'.sound.ground
  have hd : Disjoint R s.A := hb'.sound.avoids.mono_right ha
  obtain ⟨L,hl,hil,hspan⟩ := overlay hs h.closed
  let B := (J ∪ (L \ R)) ∩ A
  let K := s.K ∪ B
  have hJR : J ⊆ R := hi.subset_ground.trans_eq (onto_ground hr)
  have hKB : s.K ∪ (J ∩ A) ⊆ K :=
    union_subset_union Subset.rfl (inter_subset_inter subset_union_left Subset.rfl)
  have hJA : (a b).B ∩ A ⊆ M.closure K :=
    (hj A hsA).1.trans (M.closure_subset_closure hKB)
  have hR : areas a I = R ∪ Y := areas_insert b a s.I
  have hK : K ⊆ A := union_subset (h.paid.trans hAA) inter_subset_right
  have hB : B ⊆ R ∪ (Y \ s.A) :=
    inter_subset_left.trans (union_subset_union hJR (sdiff_subset.trans hl))
  have hind : (onto N (areas a I)).Indep (insert j K) := by
    have hri := priority_pair hr (sdiff_subset.trans hy) hi hil
    have hu := priority_pair (union_subset hr (sdiff_subset.trans hy)) hy
      (hri.subset (inter_subset_left (t := A))) h.indep
    rw [union_assoc, union_eq_self_of_subset_left sdiff_subset] at hu
    rw [hR]
    have hold : insert j s.K ⊆ insert j s.K \ (R ∪ (Y \ s.A)) := by
      intro x hx
      have hxa := insert_subset h.spare.1 h.paid hx
      exact ⟨hx,fun h' ↦ h'.elim (fun hxR ↦ disjoint_left.mp hd hxR hxa)
        (fun hxY ↦ hxY.2 hxa)⟩
    apply hu.subset
    rw [show insert j K = insert j s.K ∪ B from insert_union.symm,union_comm]
    exact union_subset_union Subset.rfl hold
  have hkg : K ⊆ M.E := ((subset_insert _ _).trans hind.of_contract.subset_ground).trans_eq r.eq.symm
  have hsp : j ∉ K := by
    rintro (hx | hx)
    · exact h.spare.2 hx
    exact (hB hx).elim (fun h' ↦ disjoint_left.mp hd h' h.spare.1) (fun h' ↦ h'.2 h.spare.1)
  refine ⟨⟨I,A,K⟩,⟨hG,hI,hA,hU,hclosed,⟨hAA h.spare.1,hsp⟩,hK,hind,?_,?_⟩,
    ⟨subset_insert _ _,hAA,subset_union_left⟩,(hj A hsA).2 K hKB⟩
  · change areas a I ∩ A ⊆ M.closure (K ∪ debts a I)
    let T := M.closure (K ∪ debts a I)
    have hdg := M.subset_closure_of_subset' (subset_union_left (t := debts a I)) hkg
    have hdebt : debts a I ⊆ T := by
      -- Each task is a terminal of a path in the ambient first matroid.
      refine M.subset_closure_of_subset' subset_union_right ?_
      apply iUnion₂_subset
      intro i hi e he
      have hsound := (r.active _ (hG hi)).sound
      obtain ⟨l,f,hp⟩ := hsound.available e he
      exact M.closure_subset_ground _ (hsound.data e l f hp).2.2.2.1
    have hT : R ∩ A ⊆ T := by
      apply (hb'.sound.span A (hclosed b (mem_insert _ _))).trans
      exact closure_subset_closure_of_subset_closure (union_subset
        (hJA.trans (M.closure_subset_closure subset_union_left))
        ((debts_in (mem_insert b s.I)).trans hdebt))
    rw [hR,union_inter_distrib_right]
    refine union_subset hT (hspan A T (fun i hi ↦ hclosed i (mem_insert_of_mem _ hi))
      (by unfold T; rw [closure_closure]) (h.defer.trans (M.closure_subset_closure
        (union_subset_union subset_union_left (debts_mono _ (subset_insert b _)))))
      ((debts_mono _ (subset_insert b _)).trans hdebt) ?_)
    rintro x ⟨hx,hxA⟩
    by_cases hxR : x ∈ R
    · exact hT ⟨hxR,hxA⟩
    exact hdg (.inr ⟨.inr ⟨hx,hxR⟩,hxA⟩)
  intro i hi'
  rcases mem_insert_iff.mp hi' with rfl | hi'
  · exact (inter_subset_inter Subset.rfl hsA).trans hJA
  exact (h.armed _ hi').trans (M.closure_subset_closure subset_union_left)

lemma Secure.solve (h : Secure M N κ U a G j s) (r : Reserve M N κ U X a G)
    {e : α} (he : e ∈ debts a s.I) :
    ∃ t, Secure M N κ U a G j t ∧ Follows s t ∧ e ∈ M.closure t.K := by
  obtain ⟨i,hi,he'⟩ := mem_iUnion₂.mp he
  have hiG := h.chosen hi
  have hc := (r.active i hiG).sound
  obtain ⟨L,F,hp⟩ := hc.available e he'
  obtain ⟨_,_,_,_,hs,hl⟩ := hc.data e L F hp
  have hls : L ⊆ M.closure s.K := (subset_inter hl
    (subset_union_right.trans ((subset_insert _ _).trans hs))).trans (h.armed i hi)
  suffices ∀ n, ∀ v, Secure M N κ U a G j v → Follows s v → (M ／ v.K).rk F = n →
      ∃ t, Secure M N κ U a G j t ∧ Follows s t ∧ e ∈ M.closure t.K from
    this _ s h (Follows.refl _) rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro v hv hsv hn
    by_cases hhit : e ∈ M.closure v.K
    · exact ⟨v,hv,hsv,hhit⟩
    obtain ⟨b,hb,ha,x,D,hx,hno⟩ := r.fresh i hiG e L F hp v.A v.K hv.size hv.inside hv.paid
      (hls.trans (M.closure_subset_closure hsv.2.2)) hhit
    obtain ⟨J,hJ,hgain⟩ := (r.active b hb).sound.gain x D F hx v.K (hv.paid.trans ha)
      (hv.k_ground r) hno
    obtain ⟨t,ht,hvt,hlt⟩ := hv.enlarge r hb ha hJ hgain
    exact ih _ (hlt.trans_eq hn) _ ht (hsv.trans hvt) rfl
end NW
