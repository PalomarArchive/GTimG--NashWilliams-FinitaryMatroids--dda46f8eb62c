module

public import NashWilliams.Nice

@[expose] public section

open Set Matroid
namespace NW
variable {α : Type*} {M N : Matroid α} {W V I J H X Y : Set α} {x : α}

lemma Unhindered.transfer (hE : M.E = N.E) (h : Unhindered (M ／ I) (N ／ I))
    (hm : M.closure J = M.closure I) (hn : I ⊆ N.closure J) :
    Unhindered (M ／ J) (N ／ J) := by
  rintro ⟨W,H,j,hb,hj,hi⟩
  have hw : W ⊆ N.E \ J := hb.subset_ground.trans_eq (by simp [hE])
  rw [onto_contract hw] at hi
  have hW : N.E \ (W \ I) ⊆ N.closure (N.E \ W) := by
    have hc : N.closure J ⊆ N.closure (N.E \ W) := by
      rw [← N.closure_inter_ground J]
      apply N.closure_subset_closure
      exact fun y hy ↦ ⟨hy.2,fun he ↦ (hw he).2 hy.1⟩
    intro y hy
    by_cases he : y ∈ I
    · exact hc (hn he)
    exact N.subset_closure _ sdiff_subset ⟨hy.1,fun he' ↦ hy.2 ⟨he',he⟩⟩
  have hk : (onto N (W \ I)).Indep (insert j H) := contract_indep_mono hi hW
  have hs : insert j H ⊆ W \ I :=
    hk.subset_ground.trans_eq (onto_ground (sdiff_subset.trans (hw.trans sdiff_subset)))
  apply h
  refine hindered_of_span ((subset_insert j H).trans hs) ?_
    ⟨hs (mem_insert _ _), hj.2⟩ ?_
  · have ht := hb.subset_closure
    rw [contract_closure_eq, closure_union_congr_right hm] at ht
    rw [contract_closure_eq]
    exact fun y hy ↦ ⟨(ht hy.1).1,hy.2⟩
  rw [onto_contract (sdiff_subset_sdiff_left (hw.trans sdiff_subset))]
  exact hk

/-- When no source has an augmenting walk, the stuck coordinates give
a wave. The strengthened condition then forces second spanning. -/
lemma Nice.span_of_no_route (h : Nice M N) (hE : M.E = N.E)
    (hm : M.Indep I) (hn : N.Indep I)
    (hno : ∀ x ∈ N.E, x ∉ N.closure I → ¬ Can M N I x) : N.E ⊆ N.closure I := by
  let D := stuck M N I
  let W := M.closure D
  have hd : D ⊆ I := stuck_subset
  have hw : W ⊆ N.E := (M.closure_subset_ground D).trans_eq hE
  have hs : N.E \ W ⊆ N.closure (I \ D) := by
    intro x hx
    have hc : Can M N I x := by
      by_contra hnc
      exact hx.2 (stuck_spans hm (hE.symm ▸ hx.1) hnc)
    have he : x ∈ N.closure I := by
      by_contra hn'
      exact hno x hx.1 hn' hc
    apply span_of_omit hn he
    intro i hi hi'
    by_contra hq
    have hh : i ∈ D := by by_contra h; exact hi' ⟨hi,h⟩
    exact hh.2 (pivot_can hm hi he hq hc)
  have hdi : (N ／ (I \ D)).Indep D := by
    rw [(hn.sdiff D).contract_indep_iff]
    exact ⟨by tauto_set,hn.subset (union_subset hd sdiff_subset)⟩
  have hdi' : (onto N W).Indep D := contract_indep_mono hdi hs
  exact (h (W := W) ⟨D,(hm.subset hd).isBasis_closure,hdi'⟩).trans
    ((closure_subset_closure_of_subset_closure hs).trans (N.closure_subset_closure sdiff_subset))

lemma Nice.contract_one (h : Nice M N) (hE : M.E = N.E) (x : α) :
    Unhindered (M ／ {x}) (N ／ {x}) := by
  rintro ⟨W,H,j,hb,hj,hi⟩
  have hw : W ⊆ M.E := hb.subset_ground.trans sdiff_subset
  have hwN := hw.trans_eq hE
  rw [onto_contract (show W ⊆ N.E \ {x} from hb.subset_ground.trans_eq (by simp [hE]))] at hi
  have he : (M ↾ W).E = (onto N W).E := (onto_ground hwN).symm
  have hm : (M ↾ W).Indep H := restrict_indep_iff.mpr ⟨hb.indep.of_contract,hb.subset⟩
  have hn := hi.subset (subset_insert j H)
  have hns : ¬ (onto N W).E ⊆ (onto N W).closure H := by
    intro hs
    exact ((hn.insert_indep_iff_of_notMem hj.2).1 hi).2
      (hs (hi.subset_ground (mem_insert _ _)))
  have hn' := h.on_wave_ground hE hw
  have hex := mt (hn'.span_of_no_route he hm hn) hns
  push Not at hex
  obtain ⟨y,hy,hyo,hcan⟩ := hex
  obtain ⟨J,t,hJ,hJ',-,ht,heq,-⟩ := augment he hm hn hyo hcan
  have htW : t ∈ W := ht.1
  have htm : t ∉ M.closure H := by
    intro ht'
    apply ht.2
    rw [restrict_closure_eq _ hb.subset hw]
    exact ⟨ht',htW⟩
  have hs := hb.subset_closure
  rw [contract_closure_eq, union_singleton] at hs
  have htc := M.closure_insert_congr (e := t) (f := x) (X := H) ⟨(hs htW).1,htm⟩
  rw [restrict_closure_eq _ (insert_subset htW hb.subset) hw, htc] at heq
  have hspan : W ⊆ (M ↾ W).closure J := by
    rw [heq]
    exact fun e he' ↦ ⟨(hs he').1, he'⟩
  have hJW := (restrict_indep_iff.1 hJ).2
  rw [restrict_closure_eq _ hJW hw] at hspan
  have hsp := h (wave_of_span hJW (hspan.trans inter_subset_left) hJ')
  exact contract_avoid hi (mem_insert j H) (hsp (hwN hj.1))

end NW
