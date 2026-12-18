module

public import NashWilliams.Records

@[expose] public section

open Set Matroid Filter
namespace NW
variable {α : Type*} {M N : Matroid α} {Z Y a : Set α} {w v : Marks α} {x : α}

/-- The third slot now stores the whole second basis, including the first.
A spare can be fixed by specifying the two membership bits at its point. -/
structure Diagram (M N : Matroid α) (Z : Set α) (w : Marks α) : Prop where
  first : (tr M Z).IsBasis (w .basis) (w .reg)
  sub : w .basis ⊆ w .extra
  second : (onto (tr N Z) (w .reg)).IsBase (w .extra)

lemma Diagram.region (h : Diagram M N Z w) (he : M.E = N.E) :
    w .reg ⊆ (tr N Z).E := h.first.subset_ground.trans_eq (tr_eq he Z)

lemma Diagram.second_sub (h : Diagram M N Z w) (he : M.E = N.E) :
    w .extra ⊆ w .reg := h.second.subset_ground.trans_eq (onto_ground (h.region he))

lemma Diagram.wave (h : Diagram M N Z w) :
    Wave (tr M Z) (tr N Z) (w .reg) :=
  ⟨_,h.first,h.second.indep.subset h.sub⟩

lemma Diagram.hindered (h : Diagram M N Z w) (he : M.E = N.E)
    (hx : x ∈ w .extra \ w .basis) : Hindered (tr M Z) (tr N Z) :=
  ⟨_,_,x,h.first,⟨h.second_sub he hx.1,hx.2⟩,h.second.indep.subset (insert_subset hx.1 h.sub)⟩

lemma Wave.diagram (h : Wave (tr M Z) (tr N Z) a) :
    ∃ w, Diagram M N Z w ∧ w .reg = a := by
  obtain ⟨H,hb,hi⟩ := h
  obtain ⟨C,hc,hs⟩ := hi.exists_isBase_superset
  exact ⟨marks a H C,⟨hb,hs,hc⟩,rfl⟩

lemma Hindered.diagram (h : Hindered (tr M Z) (tr N Z)) :
    ∃ w, Diagram M N Z w ∧ ∃ j, j ∈ w .extra \ w .basis := by
  obtain ⟨W,H,j,hb,hj,hi⟩ := h
  obtain ⟨C,hc,hs⟩ := hi.exists_isBase_superset
  exact ⟨marks W H C,⟨hb,(subset_insert _ _).trans hs,hc⟩,j,hs (mem_insert _ _),hj.2⟩

def Demand (M N : Matroid α) (Z : Set α) (w : Marks α) (x : α) :=
  x ∈ w .reg → x ∈ M.closure (w .basis) ∧
    x ∈ N.closure (w .extra ∪ ((N.E ∩ Z) \ w .reg))

lemma finite_demand [M.Finitary] [N.Finitary] (he : M.E = N.E) :
    FiniteDemand (Diagram M N) (Demand M N) := by
  intro Y w h x hx
  by_cases hr : x ∈ w .reg
  · have hm := (tr_basis.mp h.first).1.subset_closure hr
    have hW := h.region he
    have hn : x ∈ (onto (tr N Y) (w .reg)).closure (w .extra) := by
      rw [h.second.closure_eq,onto_ground hW]
      exact hr
    have hs : w .extra ∪ ((N.E ∩ Y) \ w .reg) ⊆ N.E ∩ Y :=
      union_subset ((h.second_sub he).trans hW) sdiff_subset
    rw [onto,contract_closure_eq,tr_ground,tr,restrict_closure_eq _ hs inter_subset_left] at hn
    obtain ⟨A,ha,hfa,-,hma⟩ := exists_mem_finite_closure_of_mem_closure hm
    obtain ⟨B,hb,hfb,-,hnb⟩ := exists_mem_finite_closure_of_mem_closure hn.1.1
    refine ⟨A ∪ B,hfa.union hfb,union_subset
      (ha.trans (h.first.subset.trans (tr_basis.mp h.first).2))
      (hb.trans (hs.trans inter_subset_right)),?_⟩
    intro Z v hz hv _
    refine ⟨M.closure_subset_closure (fun y hy ↦
      (hv y (.inl hy) .basis).1 (ha hy)) hma,N.closure_subset_closure ?_ hnb⟩
    intro y hy
    rcases hb hy with h' | h'
    · exact .inl ((hv y (.inr hy) .extra).1 h')
    exact .inr ⟨⟨h'.1.1,hz (.inr hy)⟩,fun hh ↦ h'.2 ((hv y (.inr hy) .reg).2 hh)⟩
  exact ⟨{x},finite_singleton _,singleton_subset_iff.2 hx,fun Z v _ hv h' ↦
    (hr ((hv x rfl .reg).2 h')).elim⟩

lemma Clean.sample (h : Clean (Diagram M N) Z w) (ha : a.Finite) (hs : a ⊆ Z) :
    ∃ Y, a ⊆ Y ∧ ∃ v, Diagram M N Y v ∧ Agree a w v := (h a ha hs).exists

lemma diagram_of_clean [M.Finitary] [N.Finitary] (he : M.E = N.E)
    (hs : ∀ i, w i ⊆ Z) (h : Clean (Diagram M N) Z w)
    (hd : ∀ x ∈ Z, Demand M N Z w x) : Diagram M N Z w := by
  have hs' : ∀ x ∈ Z, (x ∈ w .basis → x ∈ w .extra) ∧
      (x ∈ w .extra → x ∈ w .reg) ∧ (x ∈ w .reg → x ∈ N.E) := by
    intro x hx
    obtain ⟨Y,-,v,hv,ha⟩ := h.sample (finite_singleton x) (singleton_subset_iff.2 hx)
    simp only [ha x rfl .basis,ha x rfl .extra,ha x rfl .reg]
    exact ⟨fun hi ↦ hv.sub hi,fun hi ↦ hv.second_sub he hi,fun hi ↦ (hv.region he hi).1⟩
  have hbc : w .basis ⊆ w .extra := fun _ hx ↦ (hs' _ (hs _ hx)).1 hx
  have hcw : w .extra ⊆ w .reg := fun _ hx ↦ (hs' _ (hs _ hx)).2.1 hx
  have hw : w .reg ⊆ (tr N Z).E := fun _ hx ↦ ⟨(hs' _ (hs _ hx)).2.2 hx,hs _ hx⟩
  have hi : M.Indep (w .basis) := by
    apply indep_iff_forall_finite_subset_indep.2
    intro F hf hfin
    obtain ⟨Y,-,v,hv,ha⟩ := h.sample hfin (hf.trans (hs _))
    exact (tr_basis.mp hv.first).1.indep.subset fun x hx ↦ (ha _ hx .basis).1 (hf hx)
  have hn : (onto (tr N Z) (w .reg)).Indep (w .extra) := by
    apply (onto_indep_iff hw hcw).2
    rintro F hf ⟨x,hx,hxw⟩ hsub
    obtain ⟨hf',hfz⟩ := (restrict_isCircuit_iff inter_subset_left).1 hf
    obtain ⟨Y,hfy,v,hv,ha⟩ := h.sample hf'.finite (hfz.trans inter_subset_right)
    apply (onto_indep_iff (hv.region he) (hv.second_sub he)).1 hv.second.indep F
      ((restrict_isCircuit_iff inter_subset_left).2 ⟨hf',subset_inter hf'.subset_ground hfy⟩)
      ⟨x,hx,(ha x hx .reg).1 hxw⟩
    rintro y ⟨hy,hr⟩
    exact (ha _ hy .extra).1 (hsub ⟨hy,(ha _ hy .reg).2 hr⟩)
  refine ⟨tr_basis.2 ⟨hi.isBasis_of_subset_of_subset_closure (hbc.trans hcw)
    (fun x hx ↦ (hd x (hs _ hx) hx).1),hs _⟩,hbc,hn.isBase_of_spanning ?_⟩
  rw [spanning_iff_ground_subset_closure hn.subset_ground,onto_ground hw,
    onto,contract_closure_eq,tr_ground,tr,restrict_closure_eq _
      (show w .extra ∪ ((N.E ∩ Z) \ w .reg) ⊆ N.E ∩ Z from union_subset (hcw.trans hw) sdiff_subset) inter_subset_left]
  exact fun x hx ↦ ⟨⟨(hd x (hs _ hx) hx).2,hw hx⟩,fun h' ↦ h'.2 hx⟩

def Allowed (M N : Matroid α) (Z : Set α) (w : Marks α) :=
  Diagram M N Z w ∧ Clean (Diagram M N) Z w

/-- Every surviving record on a nonempty closed trace can be realized
there. All finite records of the resulting witness survive as well. -/
theorem trace_realize [M.Finitary] [N.Finitary] (he : M.E = N.E) :
    ∀ᶠ Z in traces α, Z.Nonempty → ∀ a : Set α, a.Finite → a ⊆ Z →
      ∀ w, Positive (Diagram M N) a w → ∃ v, Allowed M N Z v ∧ Agree a w v := by
  apply (trace_countable.and (finite_demand he).extend).mono
  rintro Z ⟨hc,hz⟩ hne a ha hs w hw
  obtain ⟨v,hv,hvz,hvc,hd⟩ := realize_of_extend hz hc hne ha hs hw
  exact ⟨v,⟨diagram_of_clean he hvz hvc hd,hvc⟩,hv⟩

lemma trace_positive [M.Finitary] [N.Finitary] (he : M.E = N.E)
    (ha : a.Finite) (hne : a.Nonempty) (hp : Positive (Diagram M N) a w) :
    ∀ᶠ Z in traces α, ∃ v, Allowed M N Z v ∧ Agree a w v :=
  ((trace_realize he).and (trace_subset ha.countable)).mono fun _ hz ↦
    hz.1 (hne.mono hz.2) a ha hz.2 w hp

lemma not_V_allowed [M.Finitary] [N.Finitary] (he : M.E = N.E) (hv : ¬ V M N) :
    ∀ᶠ Z in traces α, ∃ w, Allowed M N Z w ∧ ∃ j, j ∈ w .extra \ w .basis := by
  have hh : ∃ᶠ Z in traces α, Hindered (tr M Z) (tr N Z) := hv
  obtain ⟨Y,hy,hclean⟩ := (hh.and_eventually (trace_clean (Diagram M N))).exists
  obtain ⟨w,hw,j,hj⟩ := hy.diagram
  have hsub : {j} ⊆ Y := singleton_subset_iff.2 ((hw.region he (hw.second_sub he hj.1)).2)
  have hp := hclean w hw _ (finite_singleton _) hsub
  apply (trace_positive he (finite_singleton _) (singleton_nonempty _) hp).mono
  rintro Z ⟨v,hv,ha⟩
  exact ⟨v,hv,j,(ha j rfl .extra).1 hj.1,fun h ↦ hj.2 ((ha j rfl .basis).2 h)⟩

lemma not_V_hindered [M.Finitary] [N.Finitary] (he : M.E = N.E) (hv : ¬ V M N) :
    ∀ᶠ Z in traces α, Hindered (tr M Z) (tr N Z) :=
  (not_V_allowed he hv).mono fun _ ⟨_,hw,_,hj⟩ ↦ hw.1.hindered he hj

lemma trace_wave_point [M.Finitary] [N.Finitary] (he : M.E = N.E)
    (hx : ∃ᶠ Z in traces α, x ∈ largest (tr M Z) (tr N Z)) :
    ∀ᶠ Z in traces α, x ∈ largest (tr M Z) (tr N Z) := by
  obtain ⟨Y,hy,hclean⟩ := (hx.and_eventually (trace_clean (Diagram M N))).exists
  obtain ⟨w,hw,heq⟩ := (largest_wave (tr_eq he Y)).diagram
  rw [← heq] at hy
  have hsub : {x} ⊆ Y := singleton_subset_iff.2 ((hw.region he hy).2)
  have hp := hclean w hw _ (finite_singleton _) hsub
  apply (trace_positive he (finite_singleton _) (singleton_nonempty _) hp).mono
  rintro Z ⟨v,hv,ha⟩
  exact hv.1.wave.subset_largest ((ha x rfl .reg).1 hy)

end NW
