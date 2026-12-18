module

public import NashWilliams.Route

@[expose] public section

open Set Matroid
namespace NW
variable {α : Type*} {M N : Matroid α} {W V I J H X Y : Set α} {x : α}

/-- Joó's strengthened condition. The second contraction onto any wave
has rank zero, so the only wave basis is empty. -/
def Nice (M N : Matroid α) : Prop :=
  ∀ ⦃W⦄, Wave M N W → N.E ⊆ N.closure (N.E \ W)

lemma Waveless.nice (hw : Waveless M N) : Nice M N := by
  intro W h
  rw [hw h, sdiff_empty]
  exact N.subset_closure _ Subset.rfl

lemma contract_omit (hi : (M ／ X).Indep I) (hx : x ∈ I) :
    x ∉ M.closure ((I \ {x}) ∪ X) := by
  have h := hi.notMem_closure_sdiff_of_mem hx
  rw [contract_closure_eq] at h
  exact fun hx' ↦ h ⟨hx', (hi.subset_ground hx).2⟩

lemma contract_avoid (hi : (M ／ X).Indep I) (hx : x ∈ I) : x ∉ M.closure X :=
  fun h ↦ contract_omit hi hx (M.closure_subset_closure subset_union_right h)

lemma contract_indep_of_omit (his : I ⊆ M.E \ X)
    (h : ∀ x ∈ I, x ∉ M.closure ((I \ {x}) ∪ X)) : (M ／ X).Indep I := by
  apply (indep_iff_forall_notMem_closure_sdiff his).2
  intro x hx
  rw [contract_closure_eq]
  exact fun ht ↦ h x hx ht.1

lemma contract_indep_mono (hi : (M ／ X).Indep I)
    (hy : Y ⊆ M.closure X) : (M ／ Y).Indep I := by
  apply contract_indep_of_omit (M := M) fun x hx ↦
    ⟨(hi.subset_ground hx).1, fun h ↦ contract_avoid hi hx (hy h)⟩
  intro x hx
  apply mt _ (contract_omit hi hx)
  apply closure_subset_closure_of_subset_closure
  exact union_subset (M.subset_closure_of_subset' subset_union_left
    (sdiff_subset.trans hi.of_contract.subset_ground))
    (hy.trans (M.closure_subset_closure subset_union_right))

lemma Nice.unhindered (h : Nice M N) : Unhindered M N := by
  rintro ⟨W,H,j,hb,-,hi⟩
  have hj := mem_insert j H
  exact contract_avoid hi hj
    (h (W := W) ⟨H,hb,hi.subset (subset_insert _ _)⟩ (hi.of_contract.subset_ground hj))

lemma onto_onto (hV : V ⊆ W) (hW : W ⊆ N.E) : onto (onto N W) V = onto N V := by
  rw [onto, onto_ground hW, onto, onto, contract_contract]
  congr 1
  tauto_set

lemma Nice.on_wave_ground (h : Nice M N) (hE : M.E = N.E) (hW : W ⊆ M.E) :
    Nice (M ↾ W) (onto N W) := by
  rintro V ⟨H,hb,hi⟩
  have hv : V ⊆ W := hb.subset_ground
  have hw := hW.trans_eq hE
  rw [onto_onto hv hw] at hi
  have hs := hb.subset_closure
  rw [restrict_closure_eq _ (hb.subset.trans hv) hW] at hs
  have hh := h (wave_of_span hb.subset (hs.trans inter_subset_left) hi)
  rw [onto_ground hw, contract_closure_eq, show W \ V ∪ (N.E \ W) = N.E \ V by tauto_set]
  exact fun x hx ↦ ⟨hh (hw hx),fun h ↦ h.2 hx⟩

lemma nice_of_largest_basis (hE : M.E = N.E) (hw : W = largest M N)
    (hb : M.IsBasis H W) (hi : (onto N W).IsBase H) :
    Nice (M ／ H) (N ／ H) := by
  rintro V ⟨J,hJ,hj⟩
  have hv : V ⊆ N.E \ H := hJ.subset_ground.trans_eq (by simp [hE])
  rw [onto_contract hv] at hj
  have hvw : V ⊆ W := by
    have hwv : Wave (M ／ W) (N ＼ W) (V \ W) := by
      apply wave_of_span (sdiff_subset_sdiff_left hJ.subset)
      · have hs := hJ.subset_closure
        rw [contract_closure_eq] at hs ⊢
        have hs' : J ∪ H ⊆ J \ W ∪ W := by
          have := hb.subset
          tauto_set
        exact fun x hx ↦ ⟨M.closure_subset_closure hs' (hs hx.1).1,hx.2⟩
      · have hV : V ⊆ N.E := hv.trans sdiff_subset
        apply (onto_indep_iff (N := N ＼ W) (sdiff_subset_sdiff_left hV)
          (sdiff_subset_sdiff_left hJ.subset)).2
        rintro C hc ⟨x,hx,hx'⟩ hs
        apply (onto_indep_iff hV hJ.subset).1 hj C hc.of_delete ⟨x,hx,hx'.1⟩
        exact fun y hy ↦ (hs ⟨hy.1,hy.2,(hc.subset_ground hy.1).2⟩).1
    have hr := ((show Wave M N W from ⟨H,hb,hi.indep⟩).append hE hwv).subset_largest
    rw [← hw] at hr
    tauto_set
  have hs := hi.closure_eq
  rw [onto_ground (hb.subset_ground.trans_eq hE), contract_closure_eq] at hs
  rw [contract_ground, contract_closure_eq]
  intro x hx
  refine ⟨?_,hx.2⟩
  by_cases he : x ∈ V
  · refine N.closure_subset_closure ?_ (show x ∈ N.closure (H ∪ (N.E \ W)) from
      (show x ∈ N.closure (H ∪ (N.E \ W)) \ (N.E \ W) by rw [hs]; exact hvw he).1)
    tauto_set
  exact N.subset_closure_of_subset' subset_union_left (sdiff_subset.trans sdiff_subset) ⟨hx,he⟩

lemma Unhindered.normalize (h : Unhindered M N) (hE : M.E = N.E) :
    ∃ H, M.Indep H ∧ N.Indep H ∧ Nice (M ／ H) (N ／ H) := by
  obtain ⟨H,hb,hi⟩ := largest_wave hE
  exact ⟨H,hb.indep,hi.of_contract,nice_of_largest_basis hE rfl hb (h.base hE hb hi)⟩

end NW
