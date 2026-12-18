module

public import NashWilliams.Transport
public import NashWilliams.Assemble

@[expose] public section

open Matroid Set Filter
namespace NW
variable {α ι : Type*} {M N : Matroid α} {X Z D L F : Set α} {w : Marks α} {e : α}

structure Firm (M N : Matroid α) (X Z : Set α) (w : Marks α) : Prop where
  allowed : Allowed (M ／ X) (N ／ X) Z w
  left : tr (M ／ X) Z = tr M Z ／ (X ∩ Z)
  right : tr (N ／ X) Z = tr N Z ／ (X ∩ Z)

abbrev area (M N : Matroid α) (X Z : Set α) (w : Marks α) :=
  region (M ／ X) (block (N ／ X) Z w) (w .basis) (w .extra)

lemma contract_eq (he : M.E = N.E) (X : Set α) : (M ／ X).E = (N ／ X).E := by
  simp [he]

lemma Firm.bases (h : Firm M N X Z w) (he : M.E = N.E) :
    Bases (M ／ X) (block (N ／ X) Z w) (w .basis) (w .extra) :=
  h.allowed.1.bases (contract_eq he X)

lemma Firm.within (h : Firm M N X Z w) (he : M.E = N.E) :
    area M N X Z w ⊆ w .reg :=
  (h.bases he).region_subset.trans_eq (onto_ground (h.allowed.1.region (contract_eq he X)))

lemma Firm.ground (h : Firm M N X Z w) (he : M.E = N.E) :
    area M N X Z w ⊆ (tr N Z).E :=
  fun _ hx ↦ let hs := h.allowed.1.region (contract_eq he X) (h.within he hx)
             ⟨hs.1.1,hs.2⟩

lemma Firm.avoids (h : Firm M N X Z w) (he : M.E = N.E) :
    Disjoint (area M N X Z w) X :=
  disjoint_left.mpr fun _ hx ↦ ((h.bases he).region_basis.subset_ground hx).2

lemma Firm.onto_eq (h : Firm M N X Z w) (he : M.E = N.E) :
    onto (block (N ／ X) Z w) (area M N X Z w) = onto (tr N Z) (area M N X Z w) := by
  have hw := h.allowed.1.region (contract_eq he X)
  rw [block,onto_onto (h.within he) hw,h.right]
  apply onto_contract
  exact fun x hx ↦ ⟨h.ground he hx,fun h' ↦ disjoint_left.1 (h.avoids he) hx h'.1⟩

lemma Firm.path [M.Finitary] (h : Firm M N X Z w) (he : M.E = N.E)
    (hx : e ∈ area M N X Z w) :
    ∃ D L F, Recorded M (N ／ X) X Z w e D L F ∧ F ⊆ M.E ∩ Z := by
  let R := area M N X Z w
  have hg : R ⊆ M.E ∩ Z := (h.ground he).trans_eq (tr_eq he.symm Z)
  have hb : (tr (M ／ X) Z).IsBasis (w .basis ∩ R) R :=
    tr_basis.mpr ⟨(h.bases he).region_basis,hg.trans inter_subset_right⟩
  rw [h.left,← (tr M Z).contract_inter_ground_eq] at hb
  have hs := hb.subset_closure
  rw [contract_closure_eq,union_comm,tr_ground,tr,restrict_closure_eq _
    (union_subset inter_subset_right (inter_subset_right.trans hg)) inter_subset_left] at hs
  obtain ⟨D,L,F,hp,hf⟩ := (h.bases he).path hx (inter_subset_left.trans inter_subset_left)
    (hs.trans (sdiff_subset.trans inter_subset_left))
  exact ⟨D,L,F,hp,hf.trans inter_subset_right⟩

lemma trace_firm [M.Finitary] [N.Finitary] (he : M.E = N.E) (hv : ¬ V (M ／ X) (N ／ X)) :
    ∀ᶠ Z in traces α, ∃ w, Firm M N X Z w ∧ ∃ j, j ∈ w .extra \ w .basis := by
  apply ((not_V_allowed (contract_eq he X) hv).and
    ((trace_contract M X).and (trace_contract N X))).mono
  rintro Z ⟨⟨w,hw,hj⟩,hm,hn⟩
  exact ⟨w,⟨hw,hm,hn⟩,hj⟩

def TraceOffer (M N : Matroid α) (X : ι → Set α) : Offers ι α :=
  fun i e L F ↦ ∃ Z w D, Firm M N (X i) Z w ∧
    Recorded M (N ／ X i) (X i) Z w e D L F ∧ F ⊆ M.E ∩ Z

variable {cuts : ι → Set α} {i : ι} {f : Filter ι}

lemma trace_offer_realize [M.Finitary] [N.Finitary] (he : M.E = N.E)
    (hp : TraceOffer M N cuts i e L F) :
    ∀ᶠ Y in traces α, ∃ v D, Firm M N (cuts i) Y v ∧
      Recorded M (N ／ cuts i) (cuts i) Y v e D L F := by
  obtain ⟨Z,w,D,hw,hp,-⟩ := hp
  have he' := contract_eq he (cuts i)
  obtain ⟨A,hfa,ha,hfix⟩ := fixed_path hw.allowed.1 he' hp
  have hz := (hw.ground he (hp.localizes hp.reaches.mem)).2
  have hfin := hfa.insert e
  have hpos := hw.allowed.2 _ hfin (insert_subset hz ha)
  apply ((trace_positive he' hfin (insert_nonempty _ _) hpos).and ((trace_subset hfa.countable).and
    ((trace_contract M (cuts i)).and (trace_contract N (cuts i))))).mono
  rintro Y ⟨⟨v,hv,heq⟩,hay,hm,hn⟩
  exact ⟨v,D,⟨hv,hm,hn⟩,hfix Y v hv.1 hay (heq.sub (subset_insert _ _))⟩

def Covers (f : Filter ι) (cuts : ι → Set α) (E : Set α) :=
  ∀ S ⊆ E, S.Finite → ∀ᶠ i in f, S ⊆ cuts i

lemma trace_legal (he : M.E = N.E) (hc : Covers f cuts M.E) :
    Legal M f cuts (TraceOffer M N cuts) := by
  refine ⟨fun _ _ _ _ ⟨_,_,_,_,hp,_⟩ ↦ hp.lifts,
    fun _ _ _ _ ⟨_,_,_,_,hp,_⟩ ↦ hp.cut,
    fun _ _ _ _ ⟨_,_,_,hw,hp,_⟩ ↦ (hw.bases he).first.indep.subset hp.coords,
    fun _ _ _ _ ⟨_,_,_,_,hp,_⟩ ↦ hp.spans hp.reaches.mem,?_⟩
  rintro i e L F ⟨Z,w,D,hw,hp,hf⟩
  have hd := (hp.localizes.trans (hw.bases he).region_basis.subset_ground).trans sdiff_subset
  exact hc _ (insert_subset (hd hp.reaches.mem)
    (union_subset (hf.trans inter_subset_left) (hp.within.trans hd)))
    ((hp.lifts.union (hp.vertices.subset hp.within)).insert _)

def Reliable (M N : Matroid α) (f : Filter ι) (cuts : ι → Set α) (i : ι) :=
  ∀ e L F, TraceOffer M N cuts i e L F → ∀ K, (∀ᶠ j in f, K ⊆ cuts j) →
    L ⊆ M.closure K → e ∉ M.closure K → ∃ᶠ j in f, Fresh M (TraceOffer M N cuts) K F j

def requests (M N : Matroid α) (f : Filter ι) (cuts : ι → Set α) (Z : Set α) : Tasks α :=
  fun e L F ↦ F.Finite ∧ F ⊆ Z ∧ ∀ K ⊆ M.E, K.Finite → L ⊆ M.closure K →
    e ∉ M.closure K → ∃ᶠ j in f, Fresh M (TraceOffer M N cuts) K F j

lemma Firm.generate [M.Finitary] (h : Firm M N (cuts i) Z w) (he : M.E = N.E)
    (hc : Covers f cuts M.E) (hr : Reliable M N f cuts i)
    (T : Set α) (ht : ClosedTasks (requests M N f cuts Z) T)
    (hb : w .basis ∩ area M N (cuts i) Z w ⊆ T) :
    area M N (cuts i) Z w ⊆ T := by
  intro e hx
  obtain ⟨D,L,F,hp,hf⟩ := h.path he hx
  apply ht e L F (hp.vertices.subset hp.within) _
    (fun _ hy ↦ hb ⟨hp.coords hy,hp.localizes (hp.within hy)⟩)
  exact ⟨hp.lifts,hf.trans inter_subset_right,fun K hk hK ↦
    hr e L F ⟨Z,w,D,h,hp,hf⟩ K (hc K hk hK)⟩

end NW
