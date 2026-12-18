module

public import NashWilliams.Reach

@[expose] public section

open Set Matroid
namespace NW
variable {α : Type*} {M Q : Matroid α} {H C L D X A : Set α} {x i t e : α}

/-- A blocking partition for a finite exchange. -/
structure Split (M Q : Matroid α) (H L Y A : Set α) : Prop where
  left : Y ∩ A ⊆ M.closure (L ∩ A)
  right : Y \ A ⊆ Q.closure ((L \ A) ∪ (H \ L))

lemma split_or_rise (h : Bases (M ／ X) Q H C) (hl : L ⊆ H) (hly : L ⊆ D)
    (hy : D ⊆ Q.E) (hdis : D ∩ H ⊆ L) (hf : D.Finite)
    (ht : t ∈ D) (hn : t ∉ M.closure L) (hs : D ⊆ insert t (M.closure L)) :
    (∃ A, Split M Q H L D A) ∨
    ∃ J, J ⊆ D ∧ Q.Indep (J ∪ (H \ L)) ∧ insert t L ⊆ M.closure J := by
  have hdm : D ⊆ M.E := (hy.trans h.first.subset_ground).trans sdiff_subset
  have hdq : D ⊆ (Q ／ (H \ L)).E :=
    fun y hy' ↦ ⟨hy hy',fun hh ↦ hh.2 (hdis ⟨hy',hh.1⟩)⟩
  have hM := (h.first.indep.subset hl).of_contract
  have hQ := h.second.indep.subset h.sub
  have hi : (Q ／ (H \ L)).Indep L :=
    ((hQ.sdiff L).contract_indep_iff).2 ⟨disjoint_sdiff_right,hQ.subset (union_subset hl sdiff_subset)⟩
  have := M.restrict_finite hf
  have := (Q ／ (H \ L)).restrict_finite hf
  rcases finite_alternative (restrict_indep_iff.mpr ⟨hM,hly⟩)
      (restrict_indep_iff.mpr ⟨hi,hly⟩) with ⟨J,hj,hj',hgt⟩ | ⟨A,ha,hb⟩
  · right
    obtain ⟨hiJ,hsub⟩ := restrict_indep_iff.mp hj
    have hqJ := ((hQ.sdiff L).contract_indep_iff.mp (restrict_indep_iff.mp hj').1).2
    have hMJ : ((M ／ (L \ D)) ↾ D).Indep J := by
      rwa [sdiff_eq_empty.2 hly,contract_empty]
    rw [← inter_eq_left.2 hly] at hgt
    have he := (window_rise hM hf hdm hMJ hgt ht hn hs).2
    rw [sdiff_eq_empty.2 hly,union_empty] at he
    refine ⟨J,hsub,hqJ,?_⟩
    rw [he]
    exact M.subset_closure _ (insert_subset (hdm ht) hM.subset_ground)
  left
  rw [restrict_closure_eq _ (inter_subset_left.trans hly) hdm] at ha
  rw [restrict_closure_eq _ (sdiff_subset.trans hly) hdq,contract_closure_eq] at hb
  exact ⟨A,ha.trans inter_subset_left,hb.trans (inter_subset_left.trans sdiff_subset)⟩

def slice (M : Matroid α) (L D : Set α) (t : α) := insert t (D ∩ M.closure L)

/-- If no one-element enlargement of the flat allows an exchange,
every reachable vertex is in the flat. The simultaneous conclusion
about all blocking partitions lets us stop at the first exit. -/
lemma Reach.blocked (h : Bases (M ／ X) Q H C) (hl : L ⊆ H) (hd : D ∩ H ⊆ L)
    (hs : ∀ t ∈ D \ M.closure L, ∃ A, Split M Q H L (slice M L D t) A)
    (p : Reach (M ／ X) Q H C D x) :
    x ∈ M.closure L ∧ ∀ t ∈ D \ M.closure L, ∀ A, Split M Q H L (slice M L D t) A → x ∈ A := by
  have force : ∀ y ∈ D, (∀ t ∈ D \ M.closure L, ∀ A, Split M Q H L (slice M L D t) A →
      y ∈ slice M L D t → y ∈ A) → y ∈ M.closure L ∧
      ∀ t ∈ D \ M.closure L, ∀ A, Split M Q H L (slice M L D t) A → y ∈ A := by
    intro y hy hg
    have hm : y ∈ M.closure L := by
      by_contra hn
      obtain ⟨A,ha⟩ := hs y ⟨hy,hn⟩
      have hyt : y ∈ slice M L D y := mem_insert _ _
      exact hn (M.closure_subset_closure inter_subset_left
        (ha.left ⟨hyt,hg y ⟨hy,hn⟩ A ha hyt⟩))
    exact ⟨hm,fun t ht A ha ↦ hg t ht A ha (mem_insert_of_mem _ ⟨hy,hm⟩)⟩
  induction p with
  | @start x hx hxd =>
    apply force x hxd
    intro t ht A ha hy
    by_contra hn
    apply h.second.indep.notMem_closure_sdiff_of_mem hx.1
    refine Q.closure_subset_closure ?_ (ha.right ⟨hy,hn⟩)
    have hh : (L \ A) ∪ (H \ L) ⊆ H := union_subset (sdiff_subset.trans hl) sdiff_subset
    exact fun y hy ↦ ⟨h.sub (hh hy),fun he ↦ hx.2 ((show y = x from he) ▸ hh hy)⟩
  | @left x i p hi hid hu ih =>
    apply force i hid
    intro t ht A ha _
    by_contra hn
    apply hu.omit hi h.first.indep
    rw [contract_closure_eq]
    refine ⟨M.closure_subset_closure ?_ (ha.left
      ⟨mem_insert_of_mem _ ⟨p.mem,ih.1⟩,ih.2 t ht A ha⟩),
      (h.first.subset_ground (h.region_subset p.region_mem)).2⟩
    exact fun y hy ↦ .inl ⟨hl hy.1,fun he ↦ hn ((show y = i from he) ▸ hy.2)⟩
  | @right i x p hi _ hxd hu ih =>
    apply force x hxd
    intro t ht A ha hy
    by_contra hn
    apply hu.omit hi h.second.indep
    refine Q.closure_subset_closure ?_ (ha.right ⟨hy,hn⟩)
    rintro y (h' | h')
    · exact ⟨h.sub (hl h'.1),fun he ↦ h'.2 ((show y = i from he).symm ▸ ih.2 t ht A ha)⟩
    exact ⟨h.sub h'.1,fun he ↦ h'.2 (hd ⟨(show y = i from he).symm ▸ p.mem,h'.1⟩)⟩

lemma Reach.toggle (h : Bases (M ／ X) Q H C) (hl : L ⊆ H) (hld : L ⊆ D)
    (hd : D ⊆ Q.E) (hdh : D ∩ H ⊆ L) (hf : D.Finite)
    (p : Reach (M ／ X) Q H C D e) (he : e ∉ M.closure L) :
    ∃ t ∈ D \ M.closure L, ∃ J, J ⊆ D ∧ Q.Indep (J ∪ (H \ L)) ∧
      insert t L ⊆ M.closure J := by
  by_contra hno
  apply he
  refine (p.blocked h hl hdh ?_).1
  intro t ht
  have hs : slice M L D t ⊆ D := insert_subset ht.1 inter_subset_left
  have hls : L ⊆ slice M L D t :=
    (subset_inter hld (M.subset_closure _ (h.first.indep.subset hl).of_contract.subset_ground)).trans
      (subset_insert _ _)
  have hr := split_or_rise h hl hls (hs.trans hd) ((inter_subset_inter hs Subset.rfl).trans hdh)
    (hf.subset hs) (mem_insert t _) ht.2 (insert_subset_insert inter_subset_right)
  exact hr.resolve_right fun ⟨J,hj,hq,hm⟩ ↦ hno ⟨t,ht,J,hj.trans hs,hq,hm⟩
end NW
