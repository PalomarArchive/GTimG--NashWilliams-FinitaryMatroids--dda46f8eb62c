module

public import NashWilliams.Trace

@[expose] public section

open Set Filter
namespace NW

/-- A complete assignment of membership bits for the region, its first
basis, and a set of extra second coordinates. -/
inductive Slot where
  | reg | basis | extra

abbrev Marks (α : Type*) := Slot → Set α

variable {α : Type*} {a b Z : Set α} {w v u : Marks α}

def marks (W H J : Set α) : Marks α
  | .reg => W
  | .basis => H
  | .extra => J

def Agree (a : Set α) (w v : Marks α) :=
  ∀ x ∈ a, ∀ i, x ∈ w i ↔ x ∈ v i

lemma Agree.symm (h : Agree a w v) : Agree a v w :=
  fun _ hx i ↦ (h _ hx i).symm

lemma Agree.trans (h : Agree a w v) (k : Agree a v u) : Agree a w u :=
  fun _ hx i ↦ (h _ hx i).trans (k _ hx i)

lemma Agree.sub (h : Agree a w v) (hs : b ⊆ a) : Agree b w v :=
  fun _ hx ↦ h _ (hs hx)

lemma trace_marks {p : Set α → Marks α → Set α → Prop}
    (stable : ∀ a w v Z, Agree a w v → p a w Z → p a v Z)
    (h : ∀ a : Set α, a.Finite → ∀ w, ∀ᶠ Z in traces α, p a w Z) :
    ∀ᶠ Z in traces α, ∀ a : Set α, a.Finite → a ⊆ Z → ∀ w, p a w Z := by
  have h' : ∀ a : Set α, a.Finite → ∀ᶠ Z in traces α,
      ∀ W : Set α, W.Finite → W ⊆ Z → ∀ H : Set α, H.Finite → H ⊆ Z →
        ∀ J : Set α, J.Finite → J ⊆ Z → p a (marks W H J) Z :=
    fun a ha ↦ trace_fin fun W _ ↦ trace_fin fun H _ ↦ trace_fin fun J _ ↦
      h a ha (marks W H J)
  apply (trace_fin h').mono
  intro Z hz a ha hs w
  refine stable a _ w Z ?_ (hz a ha hs _ (ha.inter_of_right (w .reg))
    (inter_subset_right.trans hs) _ (ha.inter_of_right (w .basis))
    (inter_subset_right.trans hs) _ (ha.inter_of_right (w .extra))
    (inter_subset_right.trans hs))
  intro x hx i
  cases i <;> simp [marks,hx]

variable (P : Set α → Marks α → Prop)

/-- A record survives if the traces admitting a realization meet every rule. -/
def Positive (a : Set α) (w : Marks α) :=
  ∃ᶠ Y in traces α, a ⊆ Y ∧ ∃ v, P Y v ∧ Agree a w v

def Clean (Z : Set α) (w : Marks α) :=
  ∀ a : Set α, a.Finite → a ⊆ Z → Positive P a w

variable {P}

lemma Positive.congr (h : Positive P a w) (he : Agree a w v) : Positive P a v :=
  h.mono fun _ ⟨hs,u,hp,hu⟩ ↦ ⟨hs,u,hp,he.symm.trans hu⟩

lemma Positive.sub (h : Positive P a w) (hs : b ⊆ a) : Positive P b w :=
  h.mono fun _ ⟨hs',u,hp,hu⟩ ↦ ⟨hs.trans hs',u,hp,hu.sub hs⟩

lemma trace_clean (P : Set α → Marks α → Prop) :
    ∀ᶠ Z in traces α, ∀ w, P Z w → Clean P Z w := by
  let Q (a : Set α) (w : Marks α) (Z : Set α) :=
    (a ⊆ Z ∧ ∃ v, P Z v ∧ Agree a w v) → Positive P a w
  have he : ∀ᶠ Z in traces α, ∀ a : Set α, a.Finite → a ⊆ Z → ∀ w, Q a w Z := by
    apply trace_marks
    · rintro a w v Z hv h ⟨hs,u,hp,hu⟩
      exact (h ⟨hs,u,hp,hv.trans hu⟩).congr hv
    intro a _ w
    by_cases h : Positive P a w
    · exact Eventually.of_forall fun _ _ ↦ h
    exact (not_frequently.mp h).mono fun Z hh h' ↦ (hh h').elim
  exact he.mono fun Z hz w hw a ha hs ↦ hz a ha hs w ⟨hs,w,hw,fun _ _ _ ↦ Iff.rfl⟩

/-- A demand at x has finite evidence in each valid assignment. The
evidence must persist on any domain containing its coordinates. -/
def FiniteDemand (P : Set α → Marks α → Prop) (D : Set α → Marks α → α → Prop) :=
  ∀ Y w, P Y w → ∀ x ∈ Y, ∃ b : Set α, b.Finite ∧ b ⊆ Y ∧
    ∀ Z v, b ⊆ Z → Agree b w v → D Z v x

variable {D : Set α → Marks α → α → Prop}

def Extend (P : Set α → Marks α → Prop) (D : Set α → Marks α → α → Prop)
    (a : Set α) (w : Marks α) (Z : Set α) := Positive P a w →
    ∀ x ∈ Z, ∃ b : Set α, b.Finite ∧ b ⊆ Z ∧ a ⊆ b ∧ x ∈ b ∧
      ∃ v, Positive P b v ∧ Agree a w v ∧ ∀ u, Agree b v u → D Z u x

lemma FiniteDemand.extend (hd : FiniteDemand P D) :
    ∀ᶠ Z in traces α, ∀ a : Set α, a.Finite → a ⊆ Z → ∀ w, Extend P D a w Z := by
  apply trace_marks
  · intro a w v Z h he hp x hx
    obtain ⟨b,hb,hs,hab,hx',u,hu,hw,hu'⟩ := he (hp.congr h.symm) x hx
    exact ⟨b,hb,hs,hab,hx',u,hu,h.symm.trans hw,hu'⟩
  intro a ha w
  by_cases hp : Positive P a w
  · have he : ∀ x : α, ∀ᶠ Z in traces α,
        ∃ b : Set α, b.Finite ∧ b ⊆ Z ∧ a ⊆ b ∧ x ∈ b ∧
          ∃ v, Positive P b v ∧ Agree a w v ∧ ∀ u, Agree b v u → D Z u x := by
      intro x
      obtain ⟨Y,⟨hay,v,hv,he⟩,hx,hc⟩ :=
        (hp.and_eventually ((trace_mem x).and (trace_clean P))).exists
      obtain ⟨c,hc',hcy,hreq⟩ := hd Y v hv x hx
      let b := insert x (a ∪ c)
      have hb : b.Finite := (ha.union hc').insert _
      have hby : b ⊆ Y := insert_subset hx (union_subset hay hcy)
      have hcb : c ⊆ b := subset_union_right.trans (subset_insert _ _)
      exact (trace_subset hb.countable).mono fun Z hz ↦
        ⟨b,hb,hz,subset_union_left.trans (subset_insert _ _),mem_insert _ _,
          v,hc v hv b hb hby,he,fun u hu ↦ hreq _ _ (hcb.trans hz) (hu.sub hcb)⟩
    exact (trace_all he).mono fun _ h _ ↦ h
  exact Eventually.of_forall fun _ h ↦ (hp h).elim

lemma realize_of_extend (hz : ∀ b : Set α, b.Finite → b ⊆ Z → ∀ v, Extend P D b v Z)
    (hc : Z.Countable) (hne : Z.Nonempty) (ha : a.Finite) (hs : a ⊆ Z)
    (hw : Positive P a w) :
    ∃ v, Agree a w v ∧ (∀ i, v i ⊆ Z) ∧ Clean P Z v ∧ ∀ x ∈ Z, D Z v x := by
  obtain ⟨f,hf⟩ := hc.exists_eq_range hne
  let Good (s : Set α × Marks α) := s.1.Finite ∧ s.1 ⊆ Z ∧ Positive P s.1 s.2
  let Next (n : ℕ) (s t : Set α × Marks α) := s.1 ⊆ t.1 ∧ f n ∈ t.1 ∧
    Agree s.1 s.2 t.2 ∧ ∀ u, Agree t.1 t.2 u → D Z u (f n)
  have step : ∀ n s, Good s → ∃ t, Good t ∧ Next n s t := by
    rintro n ⟨b,v⟩ ⟨hb,hs',hv⟩
    obtain ⟨c,hc',hcZ,hbc,hx,u,hu,hvu,hd⟩ :=
      hz b hb hs' v hv (f n) (hf.symm ▸ mem_range_self _)
    exact ⟨(c,u),⟨hc',hcZ,hu⟩,hbc,hx,hvu,hd⟩
  obtain ⟨s,hs0,hg,hn⟩ := sequence_of_steps (show Good (a,w) from ⟨ha,hs,hw⟩) step
  have hm : Monotone fun n ↦ (s n).1 := monotone_nat_of_le_succ fun n ↦ (hn n).1
  have hcov : Z ⊆ ⋃ n, (s n).1 := by
    rw [hf]
    rintro _ ⟨n,rfl⟩
    exact mem_iUnion.mpr ⟨n+1,(hn n).2.1⟩
  let v : Marks α := fun i ↦ ⋃ n, ((s n).2 i ∩ (s n).1)
  have he : ∀ n m, n ≤ m → Agree (s n).1 (s n).2 (s m).2 := by
    intro n m hnm
    induction m, hnm using Nat.le_induction with
    | base => exact fun _ _ _ ↦ Iff.rfl
    | succ m h ih => exact ih.trans ((hn m).2.2.1.sub (hm h))
  have hev : ∀ n, Agree (s n).1 (s n).2 v := by
    intro n x hx i
    refine ⟨fun h ↦ mem_iUnion.mpr ⟨n,h,hx⟩,fun h ↦ ?_⟩
    obtain ⟨m,hy,hm'⟩ := mem_iUnion.mp h
    rcases le_total n m with hn' | hn'
    · exact (he _ _ hn' x hx i).2 hy
    exact (he _ _ hn' x hm' i).1 hy
  refine ⟨v,by simpa only [hs0] using hev 0,fun i ↦ iUnion_subset fun n ↦
    inter_subset_right.trans (hg n).2.1,?_,?_⟩
  · intro b hb hbs
    obtain ⟨n,hbn⟩ := finite_in_union hm hb (hbs.trans hcov)
    exact ((hg n).2.2.sub hbn).congr ((hev n).sub hbn)
  intro x hx
  obtain ⟨n,rfl⟩ := (show x ∈ range f from hf ▸ hx)
  exact (hn n).2.2.2 v (hev _)

end NW
