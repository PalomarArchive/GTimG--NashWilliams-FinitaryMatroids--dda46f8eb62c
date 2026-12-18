module

public import NashWilliams.Waves

@[expose] public section

open Matroid Set
namespace NW
variable {α : Type*} {M N : Matroid α} {W V H J I X Y : Set α}

/-- Lift spanning across a contraction when the contracted set has been spanned. -/
lemma lift_span (hX : X ⊆ M.closure I) (hY : Y ⊆ (M ／ X).closure J)
    (hJ : J ⊆ M.E) : X ∪ Y ⊆ M.closure (I ∪ J) := by
  rw [contract_closure_eq] at hY
  have h : X ⊆ M.closure (I ∪ J) := hX.trans (M.closure_subset_closure subset_union_left)
  exact union_subset h ((hY.trans sdiff_subset).trans
    (closure_subset_closure_of_subset_closure (union_subset
      (M.subset_closure_of_subset' subset_union_right hJ) h)))

lemma lift_indep (hi : M.IsBasis I X) (hj : (M ／ X).Indep J) :
    M.Indep (I ∪ J) := by
  rw [union_comm]
  exact (hi.contract_indep_iff.1 hj).1

lemma lift_basis (hi : M.IsBasis I X) (hj : (M ／ X).IsBasis J Y) :
    M.IsBasis (I ∪ J) (X ∪ Y) :=
  (lift_indep hi hj.indep).isBasis_of_subset_of_subset_closure
    (union_subset_union hi.subset hj.subset)
    (lift_span hi.subset_closure hj.subset_closure hj.indep.of_contract.subset_ground)

lemma Wave.append (hE : M.E = N.E) (hw : Wave M N W)
    (hv : Wave (M ／ W) (N ＼ W) V) : Wave M N (W ∪ V) := by
  obtain ⟨H, hb, hi⟩ := hw
  obtain ⟨J, hc, hj⟩ := hv
  have hW := hb.subset_ground.trans_eq hE
  have hV : V ⊆ N.E \ W := hc.subset_ground.trans_eq (by simp [hE])
  have hvN : V ⊆ N.E := hV.trans sdiff_subset
  have hd : Disjoint V W := disjoint_left.mpr fun _ hx ↦ (hV hx).2
  refine ⟨_, lift_basis hb hc, (onto_indep_iff (union_subset hW hvN)
    (union_subset_union hb.subset hc.subset)).2 ?_⟩
  rintro C hC ⟨e, he, hwv⟩ hs
  by_cases h : (C ∩ W).Nonempty
  · apply (onto_indep_iff hW hb.subset).1 hi C hC h
    rintro x ⟨hx, hw⟩
    exact (hs ⟨hx, .inl hw⟩).resolve_right fun hx' ↦ (hV (hc.subset hx')).2 hw
  have hdC : Disjoint C W := disjoint_left.mpr fun x hx hw ↦ h ⟨x,hx,hw⟩
  apply (onto_indep_iff (N := N ＼ W) hV hc.subset).1 hj C
    (delete_isCircuit_iff.2 ⟨hC,hdC⟩) ⟨e, he, hwv.resolve_left fun hw ↦ h ⟨e,he,hw⟩⟩
  rintro x ⟨hx, hv⟩
  exact (hs ⟨hx, .inr hv⟩).resolve_left fun hx' ↦ h ⟨x,hx,hb.subset hx'⟩

lemma residual_waveless (hE : M.E = N.E) :
    Waveless (M ／ largest M N) (N ＼ largest M N) := by
  intro V hv
  have h := ((largest_wave hE).append hE hv).subset_largest
  have hv' : V ⊆ M.E \ largest M N := hv.choose_spec.1.subset_ground
  exact eq_empty_of_forall_notMem fun x hx ↦ (hv' hx).2 (h (.inr hx))

lemma join_certificate (hE : M.E = N.E) (hb : M.IsBasis H W)
    (hi : (onto N W).Indep H) (hj : (M ／ W).Indep J) (hc : N.IsBasis J (N.E \ W)) :
    Disjoint H J ∧ M.Indep (H ∪ J) ∧ N.Indep (H ∪ J) ∧
    M.closure H ∪ N.closure J = M.E := by
  refine ⟨disjoint_left.mpr fun _ hx hy ↦ (hc.subset hy).2 (hb.subset hx),
    lift_indep hb hj, (hc.contract_indep_iff.1 hi).1, ?_⟩
  apply subset_antisymm (union_subset (M.closure_subset_ground _)
    ((N.closure_subset_ground _).trans_eq hE.symm))
  intro x hx
  by_cases h : x ∈ W
  · exact .inl (hb.subset_closure h)
  exact .inr (hc.subset_closure ⟨hE ▸ hx,h⟩)

lemma intersection_of_residual (hE : M.E = N.E) (hw : Wave M N W)
    (hr : Matchable (M ／ W) (N ＼ W)) : M.SatisfiesIntersection N := by
  obtain ⟨H,hb,hi⟩ := hw
  obtain ⟨J,hj,hc⟩ := hr
  rw [delete_eq_restrict, isBase_restrict_iff sdiff_subset] at hc
  exact ⟨H,J,join_certificate hE hb hi hj hc⟩

lemma matchable_of_residual (hE : M.E = N.E) (hb : M.IsBasis H W)
    (hi : (onto N W).IsBase H)
    (hr : Matchable (M ／ W) (N ＼ W)) : Matchable M N := by
  obtain ⟨J,hj,hc⟩ := hr
  rw [delete_eq_restrict, isBase_restrict_iff sdiff_subset] at hc
  refine matchable_of_span (lift_indep hb hj) ?_ hE
  have h := lift_span hc.subset_closure (Y := W)
    (show W ⊆ (onto N W).closure H by
      rw [hi.closure_eq, onto_ground (hb.subset_ground.trans_eq hE)])
    hi.indep.of_contract.subset_ground
  rw [union_comm H]
  exact Subset.trans (by tauto_set : N.E ⊆ (N.E \ W) ∪ W) h

lemma intersection_of_matchable_unhindered [M.Finitary] [N.Finitary] (hE : M.E = N.E)
    (h : ∀ (A B : Matroid α) [A.Finitary] [B.Finitary],
      A.E = B.E → Unhindered A B → Matchable A B) : M.SatisfiesIntersection N :=
  intersection_of_residual hE (largest_wave hE)
    (h _ _ (by simp [hE]) (residual_waveless hE).unhindered)
end NW
