module

public import NashWilliams.Advance

@[expose] public section

open Set Matroid
namespace NW
variable {α : Type*} {M N : Matroid α} {I : ℕ → Set α} {x i : α}

/-- In the inner recursion the independent sets need not increase. -/
structure Run (M N : Matroid α) (I : ℕ → Set α) : Prop where
  ready : ∀ n, Ready M N (I n)
  step : ∀ n, Advance M N (I n) (I (n+1))
  fair : ∀ x ∈ N.E, (∀ n, x ∉ N.closure (I n)) →
    ∃ n, ∀ m ≥ n, ¬ Can M N (I m) x

def stable (M N : Matroid α) (I : ℕ → Set α) :=
  {i | ∃ n, ∀ m ≥ n, i ∈ stuck M N (I m)}

lemma Run.mono (h : Run M N I) : Monotone fun n ↦ N.closure (I n) :=
  monotone_nat_of_le_succ fun n ↦ (h.step n).mono

lemma Run.ground (h : Run M N I) : stable M N I ⊆ M.E := by
  rintro i ⟨n,hn⟩
  exact (h.ready n).left.subset_ground (hn n le_rfl).1

/-- A coordinate needed by x at the start of this tail is needed forever. -/
lemma Run.span_stable (h : Run M N I) {n : ℕ}
    (hs : ∀ m ≥ n, x ∈ M.closure (stuck M N (I m))) :
    x ∈ M.closure (stable M N I) := by
  apply span_of_omit ((h.ready n).left.subset stuck_subset) (hs n le_rfl)
  intro i hi hno
  by_contra hneed
  apply hno
  refine ⟨n,fun m hm ↦ ?_⟩
  suffices i ∈ stuck M N (I m) ∧ x ∉ M.closure (stuck M N (I m) \ {i}) from this.1
  induction m, hm using Nat.le_induction with
  | base => exact ⟨hi,hneed⟩
  | succ m hm ih =>
    have hnew : x ∉ M.closure (I (m+1) \ {i}) := by
      intro hx
      have hu : stuck M N (I m) ∪ (I (m+1) \ {i}) ⊆ I (m+1) :=
        union_subset (h.step m).keep sdiff_subset
      have hh : x ∈ M.closure (stuck M N (I m) ∩ (I (m+1) \ {i})) := by
        rw [((h.ready (m+1)).left.subset hu).closure_inter_eq_inter_closure]
        exact ⟨hs m hm,hx⟩
      apply ih.2
      refine M.closure_subset_closure ?_ hh
      exact fun y hy ↦ ⟨hy.1,hy.2.2⟩
    refine ⟨?_,fun hx ↦ hnew (M.closure_subset_closure
      (sdiff_subset_sdiff_left stuck_subset) hx)⟩
    by_contra hnot
    apply hnew
    refine M.closure_subset_closure ?_ (hs (m+1) (Nat.le_succ_of_le hm))
    exact fun j hj ↦ ⟨hj.1,fun e ↦ hnot ((show j = i from e) ▸ hj)⟩

lemma Run.missed (h : Run M N I) (hE : M.E = N.E) (hx : x ∈ N.E)
    (hno : ∀ n, x ∉ N.closure (I n)) : x ∈ M.closure (stable M N I) := by
  obtain ⟨n,hn⟩ := h.fair x hx hno
  exact h.span_stable (n := n) fun m hm ↦
    stuck_spans (h.ready m).left (hE.symm ▸ hx) (hn m hm)

/-- Every second-matroid dependence on a stable coordinate forces
eventual membership in the first spans of the stuck coordinates. -/
lemma Run.forced (h : Run M N I) (hE : M.E = N.E) (hx : x ∈ N.E) {n : ℕ}
    (hi : ∀ m ≥ n, i ∈ stuck M N (I m)) (hx' : x ∈ N.closure (I n))
    (hp : x ∉ N.closure (I n \ {i})) : x ∈ M.closure (stable M N I) := by
  apply h.span_stable (n := n)
  intro m hm
  have hq : x ∉ N.closure (I m \ {i}) := by
    induction m, hm using Nat.le_induction with
    | base => exact hp
    | succ k hk ih => exact (h.step k).persist i (hi k hk) x (h.mono hk hx') ih
  exact stuck_spans (h.ready m).left (hE.symm ▸ hx) fun hc ↦
    (hi m hm).2 (pivot_can (h.ready m).left (hi m hm).1 (h.mono hm hx') hq hc)

lemma Run.limit_indep [N.Finitary] (h : Run M N I) (hE : M.E = N.E) :
    (onto N (M.closure (stable M N I))).Indep (stable M N I) := by
  let K := stable M N I
  let W := M.closure K
  have hw : W ⊆ N.E := (M.closure_subset_ground K).trans_eq hE
  have hk : K ⊆ W := M.subset_closure K h.ground
  apply contract_indep_of_omit (M := N) (hk.trans_eq (onto_ground hw).symm)
  intro i hi hx
  obtain ⟨k,hk'⟩ := hi
  obtain ⟨F,hF,hfin,-,hcl⟩ := exists_mem_finite_closure_of_mem_closure hx
  have hall : ∀ x ∈ F, ∃ n, ∀ m ≥ n, x ∈ N.closure (I m \ {i}) := by
    intro x hxf
    rcases hF hxf with ⟨⟨n,hn⟩,hne⟩ | he
    · exact ⟨n,fun m hm ↦ N.subset_closure _ (sdiff_subset.trans
        (h.ready m).right.subset_ground) ⟨(hn m hm).1,hne⟩⟩
    have hhit : ∃ n, x ∈ N.closure (I n) := by
      by_contra! hnot
      exact he.2 (h.missed hE he.1 hnot)
    obtain ⟨n,hn⟩ := hhit
    refine ⟨max k n,fun m hm ↦ ?_⟩
    by_contra hp
    exact he.2 (h.forced hE he.1 (n := m)
      (fun r hr ↦ hk' r ((le_of_max_le_left hm).trans hr))
      (h.mono (le_of_max_le_right hm) hn) hp)
  obtain ⟨n,hn⟩ := finite_tail hfin hall
  let m := max n k
  exact (h.ready m).right.notMem_closure_sdiff_of_mem (hk' m (le_max_right _ _)).1
    (closure_subset_closure_of_subset_closure (show F ⊆ N.closure (I m \ {i}) from
      fun x hx ↦ hn m (le_max_left _ _) x hx) hcl)

lemma Run.covers [N.Finitary] (h : Run M N I) (hE : M.E = N.E)
    (hn : Nice M N) (hx : x ∈ N.E) : ∃ n, x ∈ N.closure (I n) := by
  let K := stable M N I
  let W := M.closure K
  have hs := hn (wave_of_span (M.subset_closure K h.ground)
    Subset.rfl (h.limit_indep hE)) hx
  obtain ⟨F,hF,hfin,-,hcl⟩ := exists_mem_finite_closure_of_mem_closure hs
  have hall : ∀ y ∈ F, ∃ n, ∀ m ≥ n, y ∈ N.closure (I m) := by
    intro y hy
    have hhit : ∃ n, y ∈ N.closure (I n) := by
      by_contra! hnot
      exact (hF hy).2 (h.missed hE (hF hy).1 hnot)
    obtain ⟨n,hn⟩ := hhit
    exact ⟨n,fun _ hm ↦ h.mono hm hn⟩
  obtain ⟨n,hn⟩ := finite_tail hfin hall
  exact ⟨n,closure_subset_closure_of_subset_closure
    (show F ⊆ N.closure (I n) from fun y hy ↦ hn n le_rfl y hy) hcl⟩
end NW
