module

public import NashWilliams.Join
public import Matroid.Intersection

@[expose] public section

open Matroid Set
namespace NW
variable {α : Type*} {M N : Matroid α} {I J F C A : Set α} {x : α}

/-- Edmonds' finite theorem in the form needed for exchanges. -/
theorem finite_alternative [M.Finite] [N.Finite]
    (hm : M.Indep I) (hn : N.Indep I) :
    (∃ J, M.Indep J ∧ N.Indep J ∧ I.ncard < J.ncard) ∨
    ∃ A, M.E ∩ A ⊆ M.closure (I ∩ A) ∧ N.E \ A ⊆ N.closure (I \ A) := by
  obtain ⟨J,A,hJ,hJ',hcard⟩ := M.exists_common_ind N
  rcases lt_or_ge I.ncard J.ncard with h | h
  · exact .inl ⟨J,hJ,hJ',h⟩
  rw [hcard] at h
  obtain ⟨ha,hb⟩ := hm.isBasis'_isBasis'_of_ncard_eq hn h
  refine .inr ⟨A, ?_, ?_⟩
  · rw [inter_comm]
    exact ha.isBasis_inter_ground.subset_closure
  exact (show N.E \ A ⊆ (N.E \ A) ∩ N.E by tauto_set).trans
    hb.isBasis_inter_ground.subset_closure

/-- A common independent set in a finite window, keeping the rest of I fixed. -/
lemma window_indep (h : M.Indep I) (F : Set α) :
    ((M ／ (I \ F)) ↾ F).Indep (I ∩ F) := by
  rw [restrict_indep_iff, (h.sdiff F).contract_indep_iff]
  exact ⟨⟨by tauto_set, h.subset (by tauto_set)⟩, inter_subset_right⟩

lemma window_closure (hF : F ⊆ M.E) (hJ : J ⊆ F) :
    ((M ／ (I \ F)) ↾ F).closure J = M.closure (J ∪ (I \ F)) ∩ F := by
  rw [restrict_closure_eq _ hJ (by rw [contract_ground]; tauto_set), contract_closure_eq]
  tauto_set

lemma window_rise (hi : M.Indep I) (hF : F.Finite) (hf : F ⊆ M.E)
    (hj : ((M ／ (I \ F)) ↾ F).Indep J) (hgt : (I ∩ F).ncard < J.ncard)
    (hx : x ∈ F) (hxo : x ∉ M.closure I) (hs : F ⊆ insert x (M.closure I)) :
    M.Indep (J ∪ (I \ F)) ∧ M.closure (J ∪ (I \ F)) = M.closure (insert x I) := by
  let Q := (M ／ (I \ F)) ↾ F
  have hIJ : M.Indep (J ∪ (I \ F)) :=
    ((hi.sdiff F).contract_indep_iff.1 (restrict_indep_iff.1 hj).1).2
  have hJF : J ⊆ F := (restrict_indep_iff.1 hj).2
  have hB : Q.IsBasis (insert x (I ∩ F)) F := by
    have hsub : insert x (I ∩ F) ⊆ F := insert_subset hx inter_subset_right
    apply isBasis_iff_indep_subset_closure.2
    refine ⟨?_, hsub, ?_⟩
    · rw [restrict_indep_iff, (hi.sdiff F).contract_indep_iff]
      have hxI : x ∉ I := fun h ↦ hxo (M.subset_closure _ hi.subset_ground h)
      exact ⟨⟨by tauto_set, ((hi.insert_indep_iff_of_notMem hxI).2
        ⟨hf hx,hxo⟩).subset (union_subset (insert_subset_insert inter_subset_left)
          (sdiff_subset.trans (subset_insert x I)))⟩, hsub⟩
    · rw [window_closure hf hsub, show insert x (I ∩ F) ∪ (I \ F) = insert x I by
        rw [insert_union]; congr 1; tauto_set]
      have hxi := M.subset_closure (insert x I) (insert_subset (hf hx) hi.subset_ground)
      exact subset_inter (hs.trans (insert_subset (hxi (mem_insert _ _))
        (M.closure_subset_closure (subset_insert _ _)))) Subset.rfl
  have hbase : Q.IsBasis J F := by
    obtain ⟨K,hK,hJK⟩ := hj.subset_isBasis_of_subset hJF (by exact Subset.rfl)
    have hEq : K.ncard = (insert x (I ∩ F)).ncard := by
      rw [ncard_def, ncard_def, hK.encard_eq_encard hB]
    have hxI : x ∉ I ∩ F := fun h ↦ hxo (M.subset_closure _ hi.subset_ground h.1)
    rw [ncard_insert_of_notMem hxI (hF.subset inter_subset_right)] at hEq
    have : J = K := by
      by_contra hne
      have := ncard_lt_ncard (ssubset_of_subset_of_ne hJK hne) (hF.subset hK.subset)
      omega
    exact this.symm ▸ hK
  have hspan : F ⊆ M.closure (J ∪ (I \ F)) := by
    have ht := hbase.subset_closure
    unfold Q at ht
    rw [window_closure hf hJF] at ht
    exact ht.trans inter_subset_left
  refine ⟨hIJ, Subset.antisymm (closure_subset_closure_of_subset_closure ?_)
    (closure_subset_closure_of_subset_closure ?_)⟩
  · have hxi := M.subset_closure (insert x I) (insert_subset (hf hx) hi.subset_ground)
    exact union_subset (hJF.trans (hs.trans (insert_subset (hxi (mem_insert _ _))
      (M.closure_subset_closure (subset_insert _ _))))) (sdiff_subset.trans
        ((subset_insert _ _).trans hxi))
  · have ho := M.subset_closure _ hIJ.subset_ground
    apply insert_subset (hspan hx)
    intro y hy
    by_cases h : y ∈ F
    · exact hspan h
    exact ho (.inr ⟨hy,h⟩)

/-- No split of the finite window can block the exchange. -/
theorem window_augment (hE : M.E = N.E) (hm : M.Indep I) (hn : N.Indep I)
    (hF : F.Finite) (hf : F ⊆ M.E) {t : α}
    (hx : x ∈ F) (hxn : x ∉ N.closure I) (hsn : F ⊆ insert x (N.closure I))
    (ht : t ∈ F) (htm : t ∉ M.closure I) (hsm : F ⊆ insert t (M.closure I))
    (hblock : ∀ A : Set α, F ∩ A ⊆ M.closure ((I ∩ F ∩ A) ∪ (I \ F)) →
      F \ A ⊆ N.closure (((I ∩ F) \ A) ∪ (I \ F)) → False) :
    ∃ J, I \ F ⊆ J ∧ J ⊆ I ∪ F ∧ M.Indep J ∧ N.Indep J ∧
      M.closure J = M.closure (insert t I) ∧ N.closure J = N.closure (insert x I) := by
  have :=  (M ／ (I \ F)).restrict_finite hF
  have :=  (N ／ (I \ F)).restrict_finite hF
  rcases finite_alternative (window_indep hm F) (window_indep hn F) with
    ⟨J,hJ,hJ',hgt⟩ | ⟨A,ha,hb⟩
  · obtain ⟨hj,hmj⟩ := window_rise hm hF hf hJ hgt ht htm hsm
    obtain ⟨hj',hnj⟩ := window_rise hn hF (hf.trans_eq hE) hJ' hgt hx hxn hsn
    exact ⟨_,subset_union_right,union_subset
      ((restrict_indep_iff.1 hJ).2.trans subset_union_right)
      (sdiff_subset.trans subset_union_left),hj,hj',hmj,hnj⟩
  rw [window_closure hf (by tauto_set : I ∩ F ∩ A ⊆ F)] at ha
  rw [window_closure (hf.trans_eq hE) (by tauto_set : (I ∩ F) \ A ⊆ F)] at hb
  exact (hblock A (ha.trans inter_subset_left) (hb.trans inter_subset_left)).elim
end NW
