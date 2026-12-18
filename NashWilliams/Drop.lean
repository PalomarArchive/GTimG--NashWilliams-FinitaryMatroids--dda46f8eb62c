module

public import NashWilliams.Toggle
public import Matroid.Minor.Rank

@[expose] public section

open Matroid Set
namespace NW

variable {α : Type*} {M Q : Matroid α} {X K K' H C D L F Y : Set α} {t e : α}

lemma rank_mono_left (M : Matroid α) (hf : F.Finite) (hs : K ⊆ M.closure K') :
    (M ／ K').rk F ≤ (M ／ K).rk F := by
  rw [← ENat.natCast_le_natCast, cast_rk_eq_eRk_of_finite _ hf,cast_rk_eq_eRk_of_finite _ hf,
    ← eRelRk_eq_eRk_contract,← eRelRk_eq_eRk_contract,← M.eRelRk_closure_left K']
  exact M.eRelRk_mono_left _ hs

/-- Strict decrease for one finite lift. No calculation with possibly
infinite differences of ranks is needed. -/
lemma rank_drop (hf : F.Finite) (hk : K ⊆ M.E) (hl : L ⊆ M.E)
    (ht : t ∈ M.closure (F ∪ L)) (hn : t ∉ M.closure (K ∪ L))
    (hs : insert t (K ∪ L) ⊆ M.closure K') :
    (M ／ K').rk F < (M ／ K).rk F := by
  have htk : t ∉ K ∪ L := fun h ↦ hn (M.subset_closure _ (union_subset hk hl) h)
  have hnon : (M ／ (K ∪ L)).IsNonloop t := by
    rw [isNonloop_iff_mem_compl_loops,contract_ground,loops,contract_closure_eq,empty_union]
    exact ⟨⟨M.closure_subset_ground _ ht,htk⟩,fun h ↦ hn h.1⟩
  have ht' : t ∈ (M ／ (K ∪ L)).closure F := by
    rw [contract_closure_eq]
    exact ⟨M.closure_subset_closure (by tauto_set) ht,htk⟩
  have he := hnon.eRelRk_add_one_eq F
  rw [eRk_insert_of_mem_closure ht',eRelRk_eq_eRk_contract,contract_contract,union_singleton,
    ← cast_rk_eq_eRk_of_finite _ hf,← cast_rk_eq_eRk_of_finite _ hf,← Nat.cast_succ] at he
  have he' := (ENat.natCast_inj.mp he)
  have ha := rank_mono_left M hf hs
  have hb := rank_mono_left M hf (M.subset_closure_of_subset' (subset_union_left (t := L)) hk)
  omega

/-- Finite path, with a supplied lift for all its vertices. -/
structure Path (M Q : Matroid α) (X H C : Set α) (e : α) (D L F : Set α) : Prop where
  vertices : D.Finite
  lifts : F.Finite
  cut : F ⊆ X
  coords : L ⊆ H
  within : L ⊆ D
  hits : D ∩ H ⊆ L
  localizes : D ⊆ region (M ／ X) Q H C
  spans : D ⊆ M.closure (F ∪ L)
  reaches : Reach (M ／ X) Q H C D e

lemma finite_supports [M.Finitary] (hf : D.Finite) (hs : D ⊆ M.closure X) :
    ∃ I : Set α, I.Finite ∧ I ⊆ X ∧ D ⊆ M.closure I := by
  choose I hi hf' _ hcl using fun x hx ↦ exists_mem_finite_closure_of_mem_closure (hs (show x ∈ D from hx))
  refine ⟨⋃ x, ⋃ hx : x ∈ D, I x hx,hf.biUnion' hf',?_,?_⟩
  · intro y hy
    obtain ⟨x,hx,hy⟩ := mem_iUnion₂.mp hy
    exact hi x hx hy
  exact fun x hx ↦ M.closure_subset_closure (subset_iUnion₂ (s := I) x hx) (hcl x hx)

lemma Bases.path [M.Finitary] (h : Bases (M ／ X) Q H C)
    (he : e ∈ region (M ／ X) Q H C) (hy : Y ⊆ X)
    (hs : region (M ／ X) Q H C ⊆ M.closure (Y ∪ (H ∩ region (M ／ X) Q H C))) :
    ∃ D L F, Path M Q X H C e D L F ∧ F ⊆ Y := by
  let R := region (M ／ X) Q H C
  obtain ⟨A,ha,har,hp⟩ := Reach.finite he
  obtain ⟨I,hfi,hi,hai⟩ := finite_supports ha (har.trans hs)
  let L := (I ∩ (H ∩ R)) ∪ (A ∩ H)
  let F := I ∩ Y
  have hl : L ⊆ H := union_subset (inter_subset_right.trans inter_subset_left) inter_subset_right
  have hr : L ⊆ R := union_subset (inter_subset_right.trans inter_subset_right)
    (inter_subset_left.trans har)
  have hfl : L.Finite := (hfi.inter_of_left _).union (ha.inter_of_left _)
  have hsub : I ⊆ F ∪ L := by
    intro x hx
    exact (hi hx).elim (fun h ↦ .inl ⟨hx,h⟩) (fun h ↦ .inr (.inl ⟨hx,h⟩))
  refine ⟨A ∪ L,L,F,⟨ha.union hfl,hfi.inter_of_left _,inter_subset_right.trans hy,hl,
    subset_union_right,?_,union_subset har hr,union_subset
      (hai.trans (M.closure_subset_closure hsub))
      (M.subset_closure_of_subset' subset_union_right
        (h.first.indep.subset hl).of_contract.subset_ground),
    hp.mono subset_union_left⟩,inter_subset_right⟩
  rintro x ⟨hx,hxH⟩
  exact hx.elim (fun hxA ↦ .inr ⟨hxA,hxH⟩) id

lemma Bases.full_path [M.Finitary] (h : Bases (M ／ X) Q H C)
    (he : e ∈ region (M ／ X) Q H C) :
    ∃ D L F, Path M Q X H C e D L F := by
  have hs := h.region_basis.subset_closure
  rw [contract_closure_eq,union_comm] at hs
  obtain ⟨D,L,F,hp,-⟩ := h.path he Subset.rfl (hs.trans sdiff_subset)
  exact ⟨D,L,F,hp⟩

/-- The modified set is the finite J together with all untouched
coordinates of the region. Dropping the same F works for every larger
commitment containing K and J. -/
lemma Path.exchange (h : Bases (M ／ X) Q H C) (p : Path M Q X H C e D L F)
    (hk : K ⊆ X) (hkg : K ⊆ M.E) (he : e ∉ M.closure (K ∪ L)) :
    ∃ J ⊆ D, (onto Q (region (M ／ X) Q H C)).Indep
        (J ∪ ((H ∩ region (M ／ X) Q H C) \ L)) ∧
      L ⊆ M.closure (K ∪ J) ∧
      ∀ K', K ∪ J ⊆ K' → (M ／ K').rk F < (M ／ K).rk F := by
  have hc : M ／ K ／ X = M ／ X := by rw [contract_contract,union_eq_self_of_subset_left hk]
  have hb : Bases (M ／ K ／ X) Q H C := hc.symm ▸ h
  have pr : Reach (M ／ K ／ X) Q H C D e := hc.symm ▸ p.reaches
  have hn : e ∉ (M ／ K).closure L := by
    rw [contract_closure_eq,union_comm]
    exact fun h ↦ he h.1
  obtain ⟨t,⟨ht,hnot⟩,J,hj,hq,hspan⟩ := pr.toggle hb p.coords p.within
    (p.localizes.trans h.region_subset) p.hits p.vertices hn
  rw [contract_closure_eq,union_comm] at hspan
  have htk := (h.first.subset_ground (h.region_subset (p.localizes ht))).2
  rw [contract_closure_eq,union_comm] at hnot
  let R := region (M ／ X) Q H C
  have hcr : C \ R ⊆ H \ L := by
    rintro x ⟨hx,hnx⟩
    exact ⟨by by_contra hx'; exact hnx (Reach.start ⟨hx,hx'⟩ (mem_univ _)),
      fun h' ↦ hnx (p.localizes (p.within h'))⟩
  have hsr : J ∪ ((H ∩ R) \ L) ⊆ R := union_subset (hj.trans p.localizes)
    (sdiff_subset.trans inter_subset_right)
  have htL := hspan.trans sdiff_subset
  refine ⟨J,hj,h.region_indep hsr rfl (hq.subset ?_),
    (subset_insert t L).trans htL,?_⟩
  · exact union_subset (union_subset_union Subset.rfl (sdiff_subset_sdiff_left inter_subset_left))
      (hcr.trans subset_union_right)
  intro K' hk'
  apply rank_drop p.lifts hkg (h.first.indep.subset p.coords).of_contract.subset_ground
    (p.spans ht) (fun hx ↦ hnot ⟨hx,fun h' ↦ htk (hk h')⟩)
  have hs' := htL.trans (M.closure_subset_closure hk')
  exact insert_subset (hs' (mem_insert _ _)) (union_subset
    (M.subset_closure_of_subset' (subset_union_left.trans hk') hkg)
    ((subset_insert t L).trans hs'))
end NW
