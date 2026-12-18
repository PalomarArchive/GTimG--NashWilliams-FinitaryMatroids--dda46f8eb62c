module

public import NashWilliams.ChainFilter
public import Mathlib.Combinatorics.Matroid.Rank.Cardinal

@[expose] public section

open Cardinal Matroid Set
namespace NW
universe u
variable {α : Type u} {M N : Matroid α} {X Y R B C : Set α}

/-- A single countable rule for preserving specified spans on arbitrary
closed domains, with no size bound on the domain. -/
lemma support_rule [M.Finitary] (hs : Y ⊆ M.closure B) :
    ∃ g, CRule g ∧ ∀ A, Closed g A → Y ∩ A ⊆ M.closure (B ∩ A) := by
  choose F hf hfin _ he using fun x hx ↦ exists_mem_finite_closure_of_mem_closure
    (hs (show x ∈ Y from hx))
  let g (S : Set α) := ⋃ x, ⋃ hx : x ∈ S ∩ Y, F x hx.2
  refine ⟨g,fun S hS ↦ ((hS.inter_of_left Y).biUnion' fun x hx ↦ hfin x hx.2).countable,?_⟩
  rintro A ha x ⟨hx,hxa⟩
  refine M.closure_subset_closure (subset_inter (hf x hx) ?_) (he x hx)
  exact fun y hy ↦ ha {x} (finite_singleton _) (singleton_subset_iff.2 hxa)
    (mem_iUnion₂.mpr ⟨x,⟨rfl,hx⟩,hy⟩)

lemma tail_rule [N.Finitary] (hr : R ⊆ N.E) (hc : (onto N R).IsBase C) (hb : B ⊆ C) :
    ∃ g, CRule g ∧ ∀ A, Closed g A → (onto N (R \ A)).Indep (B \ A) := by
  obtain ⟨g,hg,hs⟩ := support_rule hc.isBasis_ground.subset_closure
  rw [onto_ground hr] at hs
  refine ⟨g,hg,?_⟩
  intro A ha
  have hcr := hc.subset_ground.trans_eq (onto_ground hr)
  have hba := (hc.indep.inter_right A).isBasis_of_subset_of_subset_closure
    (inter_subset_inter hcr Subset.rfl) (hs _ ha)
  have hi : (onto N R ／ (R ∩ A)).Indep (C \ (R ∩ A)) :=
    hba.contract_indep_sdiff_iff.mpr (hc.indep.subset (union_subset sdiff_subset inter_subset_left))
  rw [onto,contract_contract,show N.E \ R ∪ R ∩ A = N.E \ (R \ A) by tauto_set] at hi
  exact hi.subset fun x hx ↦ ⟨hb hx.1,fun h ↦ hx.2 h.2⟩

lemma small_supplement [M.Finitary] (hb : (M ／ X).IsBasis B R) :
    ∃ D, D ⊆ R ∧ #D ≤ #X ∧ R ⊆ M.closure (B ∪ D) := by
  have hr := hb.subset_ground.trans sdiff_subset
  obtain ⟨D,hd⟩ := (M ／ B).exists_isBasis (R \ B) (sdiff_subset_sdiff_left hr)
  have hs : D ⊆ (M ／ B).closure X := by
    have h := hb.subset_closure
    rw [contract_closure_eq,union_comm] at h
    rw [contract_closure_eq]
    exact fun _ hx ↦ ⟨(h (hd.subset hx).1).1,(hd.subset hx).2⟩
  have hle := hd.indep.cardinalMk_le_cRk_of_subset hs
  rw [cRk_closure] at hle
  refine ⟨D,hd.subset.trans sdiff_subset,hle.trans (cRk_le_cardinalMk _ _),?_⟩
  have h := hd.subset_closure
  rw [contract_closure_eq,union_comm] at h
  intro x hx
  by_cases hxb : x ∈ B
  · exact M.subset_closure_of_subset' subset_union_left hb.indep.of_contract.subset_ground hxb
  exact (h ⟨hx,hxb⟩).1

structure Packet (α : Type u) where
  R : Set α
  B : Set α
  D : Set α
  sample : Set α
  rule : Set α → Set α
  offer : Tasks α

structure Sound (M N : Matroid α) (X : Set α) (a : Packet α) : Prop where
  ground : a.R ⊆ N.E
  avoids : Disjoint a.R X
  basis : a.B ⊆ a.R
  tasks : a.D ⊆ a.sample
  size : #a.sample ≤ max ℵ₀ #X
  count : CRule a.rule
  tail : ∀ A, Closed a.rule A → (onto N (a.R \ A)).Indep (a.B \ A)
  span : ∀ A, Closed a.rule A → a.R ∩ A ⊆ M.closure ((a.B ∩ A) ∪ a.D)
  spare : ∃ j ∈ a.sample, j ∈ a.R \ a.B ∧ (onto N a.R).Indep (insert j a.B)
  available : ∀ e ∈ a.D, ∃ L F, a.offer e L F
  data : ∀ e L F, a.offer e L F → F.Finite ∧ F ⊆ X ∧ (M ／ X).Indep L ∧
    e ∈ M.closure (F ∪ L) ∧ insert e (F ∪ L) ⊆ a.sample ∧ L ⊆ a.B
  gain : ∀ e L F, a.offer e L F → ∀ K ⊆ X, K ⊆ M.E → e ∉ M.closure (K ∪ L) →
    ∃ J, (onto N a.R).Indep J ∧ ∀ A, a.sample ⊆ A →
      a.B ∩ A ⊆ M.closure (K ∪ (J ∩ A)) ∧
      ∀ K', K ∪ (J ∩ A) ⊆ K' → (M ／ K').rk F < (M ／ K).rk F

lemma packet_exists [M.Finitary] [N.Finitary] (he : M.E = N.E)
    (hh : Hindered (M ／ X) (N ／ X)) : ∃ a, Sound M N X a := by
  obtain ⟨W,H,j,hb,hj,hi⟩ := hh
  have hw : W ⊆ N.E \ X := hb.subset_ground.trans_eq (contract_eq he X)
  rw [onto_contract hw] at hi
  obtain ⟨C,hc,hsub⟩ := hi.exists_isBase_superset
  have hwe := hw.trans sdiff_subset
  have h : Bases (M ／ X) (onto N W) H C :=
    ⟨by rw [onto_ground hwe]; exact hb,hc,(subset_insert _ _).trans hsub⟩
  let R := region (M ／ X) (onto N W) H C
  let B := H ∩ R
  have hrw : R ⊆ W := h.region_subset.trans_eq (onto_ground hwe)
  have hr := hrw.trans hwe
  have hq : onto (onto N W) R = onto N R := onto_onto hrw hwe
  have hcr : (onto N R).IsBase (C ∩ R) := hq ▸ h.region_base
  have hbr : (M ／ X).IsBasis B R := h.region_basis
  obtain ⟨D,hdr,hd,hs⟩ := small_supplement hbr
  obtain ⟨g,hg,hg'⟩ := support_rule hs
  obtain ⟨k,hk,hk'⟩ := tail_rule hr hcr (inter_subset_inter h.sub Subset.rfl)
  choose V L F hp using fun e he ↦ h.full_path (hdr (show e ∈ D from he))
  let S := insert j (D ∪ ⋃ e, ⋃ he : e ∈ D, (V e he ∪ F e he))
  let P : Tasks α := fun e l f ↦ ∃ A, Path M (onto N W) X H C e A l f ∧ A ∪ f ⊆ S
  have hjr : j ∈ R := Reach.start ⟨hsub (mem_insert _ _),hj.2⟩ (mem_univ _)
  have hD : D ⊆ S := subset_union_left.trans (subset_insert _ _)
  have hsize : #S ≤ max ℵ₀ #X := by
    have h₀ := le_max_left ℵ₀ #X
    have h₁ := hd.trans (le_max_right ℵ₀ #X)
    unfold S
    rw [← singleton_union]
    exact bound_union h₀ (bound_count h₀ (countable_singleton _))
      (bound_union h₀ h₁ (bound_biUnion h₀ h₁ fun e he ↦ bound_count h₀
        ((hp e he).vertices.union (hp e he).lifts).countable))
  refine ⟨⟨R,B,D,S,fun A ↦ g A ∪ k A,P⟩,hr,disjoint_left.mpr
    (fun _ hx ↦ (hw (hrw hx)).2),hbr.subset,hD,hsize,combine_rule hg hk,
    fun A ha ↦ hk' A (closed_pair ha).2,?_,⟨j,mem_insert _ _,⟨hjr,fun hx ↦ hj.2 hx.1⟩,
      hcr.indep.subset (insert_subset ⟨hsub (mem_insert _ _),hjr⟩
        (inter_subset_inter h.sub Subset.rfl))⟩,?_,?_,?_⟩
  · intro A ha
    exact (hg' A (closed_pair ha).1).trans (M.closure_subset_closure
      (show (B ∪ D) ∩ A ⊆ B ∩ A ∪ D from fun _ hx ↦ hx.1.elim (fun h ↦ .inl ⟨h,hx.2⟩) Or.inr))
  · intro e he
    exact ⟨L e he,F e he,V e he,hp e he,fun y hy ↦ mem_insert_of_mem _
      (.inr (mem_iUnion₂.mpr ⟨e,he,hy⟩))⟩
  · rintro e l f ⟨A,ha,hs'⟩
    have hAS := subset_union_left.trans hs'
    exact ⟨ha.lifts,ha.cut,h.first.indep.subset ha.coords,ha.spans ha.reaches.mem,
      insert_subset (hAS ha.reaches.mem) (union_subset (subset_union_right.trans hs')
        (ha.within.trans hAS)),fun x hx ↦ ⟨ha.coords hx,ha.localizes (ha.within hx)⟩⟩
  rintro e l f ⟨A,ha,hs'⟩ K hK hkg hn
  obtain ⟨J,hj',hind,hspan,hdrop⟩ := ha.exchange h hK hkg hn
  change (onto (onto N W) R).Indep (J ∪ (B \ l)) at hind
  rw [hq] at hind
  refine ⟨_,hind,?_⟩
  intro T ht
  have hst : K ∪ J ⊆ K ∪ (J ∪ (B \ l)) ∩ T :=
    union_subset_union Subset.rfl (subset_inter subset_union_left
      (hj'.trans (subset_union_left.trans (hs'.trans ht))))
  refine ⟨?_,fun K' hk' ↦ hdrop K' (hst.trans hk')⟩
  rintro x ⟨hx,hxt⟩
  by_cases hxl : x ∈ l
  · exact M.closure_subset_closure hst (hspan hxl)
  have hgJ := hind.of_contract.subset_ground
  rw [← he] at hgJ
  exact M.subset_closure _ (union_subset hkg (inter_subset_left.trans hgJ))
    (.inr ⟨.inr ⟨hx,hxl⟩,hxt⟩)
end NW
