module

public import NashWilliams.Pressure
public import NashWilliams.Diagram

@[expose] public section

open Matroid Set Filter
namespace NW
variable {α : Type*} {M N : Matroid α} {X Z A D L F : Set α} {w : Marks α} {x i : α}

abbrev block (N : Matroid α) (Z : Set α) (w : Marks α) := onto (tr N Z) (w .reg)

lemma Diagram.bases (h : Diagram M N Z w) (he : M.E = N.E) :
    Bases M (block N Z w) (w .basis) (w .extra) := by
  refine ⟨?_,h.second,h.sub⟩
  rw [block,onto_ground (h.region he)]
  exact (tr_basis.mp h.first).1

def FixedOn (M N : Matroid α) (Z : Set α) (w : Marks α)
    (P : Set α → Marks α → Prop) :=
  ∃ A : Set α, A.Finite ∧ A ⊆ Z ∧
    ∀ Y v, Diagram M N Y v → A ⊆ Y → Agree A w v → P Y v

variable {P P' : Set α → Marks α → Prop}

lemma FixedOn.mono (h : FixedOn M N Z w P)
    (hp : ∀ Y v, Diagram M N Y v → P Y v → P' Y v) : FixedOn M N Z w P' := by
  obtain ⟨A,hf,hs,ha⟩ := h
  exact ⟨A,hf,hs,fun Y v hv hy he ↦ hp Y v hv (ha Y v hv hy he)⟩

lemma FixedOn.and (h : FixedOn M N Z w P) (h' : FixedOn M N Z w P') :
    FixedOn M N Z w (fun Y v ↦ P Y v ∧ P' Y v) := by
  obtain ⟨A,hf,hs,ha⟩ := h
  obtain ⟨B,hg,ht,hb⟩ := h'
  exact ⟨A ∪ B,hf.union hg,union_subset hs ht,fun Y v hv hy he ↦
    ⟨ha Y v hv (subset_union_left.trans hy) (he.sub subset_union_left),
     hb Y v hv (subset_union_right.trans hy) (he.sub subset_union_right)⟩⟩

lemma fixed_all (hf : A.Finite) {p : α → Set α → Marks α → Prop}
    (h : ∀ x ∈ A, FixedOn M N Z w (p x)) :
    FixedOn M N Z w (fun Y v ↦ ∀ x ∈ A, p x Y v) := by
  choose B hf' hs hp using h
  refine ⟨_,hf.biUnion' hf',?_,?_⟩
  · intro y hy
    obtain ⟨x,hx,h⟩ := mem_iUnion₂.mp hy
    exact hs x hx h
  intro Y v hv hy he x hx
  have hsub := subset_iUnion₂ (s := B) x hx
  exact hp x hx Y v hv (hsub.trans hy) (he.sub hsub)

lemma fixed_bits (M N : Matroid α) (w : Marks α) (hf : A.Finite) (hs : A ⊆ Z) :
    FixedOn M N Z w (fun Y v ↦ A ⊆ Y ∧ Agree A w v) :=
  ⟨A,hf,hs,fun _ _ _ h h' ↦ ⟨h,h'⟩⟩

lemma fixed_point (M N : Matroid α) (w : Marks α) (hx : x ∈ Z) :
    FixedOn M N Z w (fun Y v ↦ x ∈ Y ∧ ∀ k, x ∈ w k ↔ x ∈ v k) :=
  (fixed_bits M N w (finite_singleton _) (singleton_subset_iff.2 hx)).mono
    fun _ _ _ h ↦ ⟨h.1 rfl,h.2 x rfl⟩

lemma fixed_first [M.Finitary] (h : Diagram M N Z w)
    (hx : x ∈ Z) (hu : Uses M (w .basis) x i) :
    FixedOn M N Z w (fun _ v ↦ Uses M (v .basis) x i) := by
  obtain ⟨A,ha,hf,-,hs⟩ := exists_mem_finite_closure_of_mem_closure hu
  have haz := ha.trans (insert_subset hx (sdiff_subset.trans
    (h.first.subset.trans (tr_basis.mp h.first).2)))
  apply (fixed_bits M N w hf haz).mono
  rintro Y v hv ⟨-,he⟩
  apply M.closure_subset_closure _ hs
  intro y hy
  rcases mem_insert_iff.mp (ha hy) with rfl | h'
  · exact mem_insert _ _
  exact mem_insert_of_mem _ ⟨(he y hy .basis).1 h'.1,h'.2⟩

lemma fixed_second [N.Finitary] (h : Diagram M N Z w) (he : M.E = N.E)
    (hi : i ∈ w .extra) (hx : x ∈ w .reg) (hu : Uses (block N Z w) (w .extra) x i) :
    FixedOn M N Z w (fun _Y v ↦ x ∈ v .reg ∧ i ∈ v .extra ∧
      Uses (block N _Y v) (v .extra) x i) := by
  have hsub : insert x (w .extra \ {i}) ∪ ((N.E ∩ Z) \ w .reg) ⊆ N.E ∩ Z :=
    union_subset ((insert_subset hx (sdiff_subset.trans (h.second_sub he))).trans (h.region he))
      sdiff_subset
  rw [Uses,block,onto,contract_closure_eq,tr_ground,tr,
    restrict_closure_eq _ hsub inter_subset_left] at hu
  obtain ⟨A,ha,hf,-,hs⟩ := exists_mem_finite_closure_of_mem_closure hu.1.1
  apply (((fixed_point M N w (h.region he hx).2).and
    (fixed_point M N w (h.region he (h.second_sub he hi)).2)).and
      (fixed_bits M N w hf (ha.trans (hsub.trans inter_subset_right)))).mono
  rintro Y v hv ⟨⟨hx',hi'⟩,hay,ha'⟩
  have hxv := (hx'.2 .reg).1 hx
  have hiv := (hi'.2 .extra).1 hi
  have hsub' : insert x (v .extra \ {i}) ∪ ((N.E ∩ Y) \ v .reg) ⊆ N.E ∩ Y :=
    union_subset ((insert_subset hxv (sdiff_subset.trans (hv.second_sub he))).trans (hv.region he))
      sdiff_subset
  refine ⟨hxv,hiv,?_⟩
  rw [Uses,block,onto,contract_closure_eq,tr_ground,tr,
    restrict_closure_eq _ hsub' inter_subset_left]
  refine ⟨⟨N.closure_subset_closure ?_ hs,hv.region he (hv.second_sub he hiv)⟩,
    fun hn ↦ hn.2 (hv.second_sub he hiv)⟩
  intro y hy
  rcases ha hy with h' | h'
  · left
    rcases mem_insert_iff.mp h' with rfl | h'
    · exact mem_insert _ _
    exact mem_insert_of_mem _ ⟨(ha' y hy .extra).1 h'.1,h'.2⟩
  exact .inr ⟨⟨h'.1.1,hay hy⟩,fun hh ↦ h'.2 ((ha' y hy .reg).2 hh)⟩

abbrev Walk (M N : Matroid α) (Z : Set α) (w : Marks α) (D : Set α) :=
  Reach M (block N Z w) (w .basis) (w .extra) D

lemma fixed_walk [M.Finitary] [N.Finitary] (h : Diagram M N Z w) (he : M.E = N.E)
    (p : Walk M N Z w D x) :
    FixedOn M N Z w (fun Y v ↦ Walk M N Y v D x) := by
  have hz : region M (block N Z w) (w .basis) (w .extra) ⊆ Z :=
    ((h.bases he).region_subset.trans_eq (onto_ground (h.region he))).trans (tr_basis.mp h.first).2
  induction p with
  | start hx hd =>
    apply (fixed_point M N w (h.region he (h.second_sub he hx.1)).2).mono
    exact fun Y v _ hy ↦ Reach.start
      ⟨(hy.2 .extra).1 hx.1,fun h' ↦ hx.2 ((hy.2 .basis).2 h')⟩ hd
  | left p hi hd hu ih =>
    apply ((ih.and (fixed_first h (hz p.region_mem) hu)).and
      (fixed_point M N w ((tr_basis.mp h.first).2 (h.first.subset hi)))).mono
    exact fun Y v _ hy ↦ Reach.left hy.1.1 ((hy.2.2 .basis).1 hi) hd hy.1.2
  | right p hi hx hd hu ih =>
    rw [block,onto_ground (h.region he)] at hx
    apply (ih.and (fixed_second h he hi hx hu)).mono
    rintro Y v hv ⟨hp,hx',hi',hu'⟩
    exact Reach.right hp hi' (by rw [block,onto_ground (hv.region he)]; exact hx') hd hu'

abbrev Recorded (M N : Matroid α) (X Z : Set α) (w : Marks α) (e : α) (D L F : Set α) :=
  Path M (block N Z w) X (w .basis) (w .extra) e D L F

lemma fixed_path [M.Finitary] [N.Finitary] (h : Diagram (M ／ X) N Z w)
    (he : (M ／ X).E = N.E) (p : Recorded M N X Z w x D L F) :
    FixedOn (M ／ X) N Z w (fun Y v ↦ Recorded M N X Y v x D L F) := by
  have hdz := ((p.localizes.trans (h.bases he).region_subset).trans_eq
    (onto_ground (h.region he))).trans (tr_basis.mp h.first).2
  have hs := fixed_all p.vertices (p := fun y Y v ↦ Walk (M ／ X) N Y v univ y)
    fun y hy ↦ fixed_walk h he (p.localizes hy)
  apply ((hs.and (fixed_walk h he p.reaches)).and (fixed_bits _ _ w p.vertices hdz)).mono
  rintro Y v hv ⟨⟨hr,hp⟩,-,ha⟩
  exact ⟨p.vertices,p.lifts,p.cut,fun y hy ↦ (ha y (p.within hy) .basis).1 (p.coords hy),
    p.within,fun y hy ↦ p.hits ⟨hy.1,(ha y hy.1 .basis).2 hy.2⟩,
    fun y hy ↦ hr y hy,p.spans,hp⟩

end NW
