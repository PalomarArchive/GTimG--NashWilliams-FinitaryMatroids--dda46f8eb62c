module

public import NashWilliams.Offers

@[expose] public section

open Set Matroid Filter
namespace NW

variable {α ι : Type*} {M N : Matroid α} [M.Finitary] [N.Finitary]
    {f : Filter ι} {X : ι → Set α} {i : ι} {Z : Set α}

lemma initial_stage (he : M.E = N.E) (hc : Covers f X M.E)
    (hr : Reliable M N f X i) (hv : ¬ V (M ／ X i) (N ／ X i)) :
    ∀ᶠ Z in traces α, ∃ j s, Valid M (tr N Z) (requests M N f X Z) j s := by
  apply (trace_firm he hv).mono
  rintro Z ⟨w,h,j,hj⟩
  let R := area M N (X i) Z w
  have hjr : j ∈ R := Reach.start hj (mem_univ _)
  refine ⟨j,⟨R,w .basis ∩ R,∅⟩,h.ground he,?_,fun h' ↦ hj.2 h'.1,
    empty_subset _,finite_empty,fun T _ ht hb ↦ h.generate he hc hr T ht hb⟩
  have hi := (h.bases he).region_base.indep
  rw [h.onto_eq he] at hi
  exact hi.subset (insert_subset ⟨hj.1,hjr⟩ (inter_subset_inter h.allowed.1.sub Subset.rfl))

/-- One countable domain for all finite requests. The filter f and its
stationary sets refer throughout to the original index set. -/
lemma simultaneous (he : M.E = N.E) (hc : Covers f X M.E)
    (hr : ∀ᶠ i in f, Reliable M N f X i) :
    ∀ᶠ Z in traces α, ∀ K : Set α, K.Finite → K ⊆ Z →
      ∀ F : Set α, F.Finite → F ⊆ Z → ∀ j ∈ Z, insert j K ⊆ M.E →
        (∃ᶠ a in f, Fresh M (TraceOffer M N X) K F a) →
        ∃ a w e D L, Reliable M N f X a ∧ insert j K ⊆ X a ∧ Firm M N (X a) Z w ∧
          Recorded M (N ／ X a) (X a) Z w e D L F ∧ e ∉ M.closure (K ∪ L) := by
  apply trace_fin
  intro K hk
  apply trace_fin
  intro F _
  apply trace_all
  intro j
  by_cases hg : insert j K ⊆ M.E
  · by_cases hf : ∃ᶠ a in f, Fresh M (TraceOffer M N X) K F a
    · obtain ⟨a,⟨e,L,hp,hn⟩,ha,hs⟩ :=
        (hf.and_eventually (hr.and (hc _ hg (hk.insert j)))).exists
      apply (trace_offer_realize he hp).mono
      rintro Z ⟨w,D,hw,hp'⟩ _ _
      exact ⟨a,w,e,D,L,ha,hs,hw,hp',hn⟩
    exact Eventually.of_forall fun _ _ h ↦ (hf h).elim
  exact Eventually.of_forall fun _ h ↦ (hg h).elim

lemma trace_supply (he : M.E = N.E) (hc : Covers f X M.E)
    (hr : ∀ᶠ i in f, Reliable M N f X i) :
    ∀ᶠ Z in traces α, Supply M (tr N Z) (requests M N f X Z) := by
  apply (simultaneous he hc hr).mono
  rintro Z hz x L F ⟨hf,hfz,hs⟩ j hj K hk hfin hl hn
  have hg : (tr N Z).E ⊆ M.E := inter_subset_left.trans_eq he.symm
  have hkg := hk.trans hg
  obtain ⟨a,w,e,D,B,ha,hX,hw,hp,hno⟩ := hz K hfin (hk.trans inter_subset_right)
    F hf hfz j hj.2 (insert_subset (hg hj) hkg) (hs K hkg hfin hl hn)
  obtain ⟨J,hjD,hi,hspan,hdrop⟩ := hp.exchange (hw.bases he)
    ((subset_insert j K).trans hX) hkg hno
  rw [hw.onto_eq he] at hi
  let R := area M N (X a) Z w
  refine ⟨R,J ∪ ((w .basis ∩ R) \ B),J,hw.ground he,(hw.avoids he).mono_right hX,hi,?_,
    hp.vertices.subset hjD,subset_union_left,hdrop _ Subset.rfl⟩
  intro T ht ht' hsub
  apply hw.generate he hc ha T ht'
  intro y hy
  by_cases hyb : y ∈ B
  · have hkj : K ∪ J ⊆ T := (union_subset_union Subset.rfl subset_union_left).trans hsub
    exact ht (M.closure_subset_closure hkj (hspan hyb))
  exact hsub (.inr (.inr ⟨hy,hyb⟩))

/-- Proposition 5.3 for either indexing when the cuts cover the ground
in the sense of the filter. -/
theorem V.contract_covering (hv : V M N) (he : M.E = N.E)
    (hc : Covers f X M.E) (hp : Presses f X) :
    ∀ᶠ i in f, V (M ／ X i) (N ／ X i) := by
  by_contra hbad
  have hr : ∀ᶠ i in f, Reliable M N f X i := uniform_fresh (trace_legal he hc) hp
  obtain ⟨i,hi,hi'⟩ := ((not_eventually.mp hbad).and_eventually hr).exists
  have h := (trace_countable.and hv).and
    ((initial_stage he hc hi' hi).and (trace_supply he hc hr))
  obtain ⟨Z,⟨hz,hu⟩,⟨j,s,hs⟩,hsp⟩ := h.exists
  exact hu (supply_hindered he hz hsp hs)

end NW
