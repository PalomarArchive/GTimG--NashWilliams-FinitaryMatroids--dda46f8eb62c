module

public import NashWilliams.Limit

@[expose] public section

open Matroid Set
namespace NW
variable {α : Type*} {M N : Matroid α} {I J : Set α} {x : α}

lemma exists_run (hE : M.E = N.E) (hn : Nice M N) {f : ℕ → α}
    (hf : N.E = range f) : ∃ s, Run M N s := by
  classical
  let A (I : Set α) (n : ℕ) := f n ∉ N.closure I ∧ Can M N I (f n)
  let R (_ : ℕ) (I J : Set α) := Advance M N I J ∧
    ∀ n, A I n → ∃ k ≤ n, f k ∉ N.closure I ∧ f k ∈ N.closure J
  have step : ∀ m I, Ready M N I → ∃ J, Ready M N J ∧ R m I J := by
    intro m I hi
    by_cases h : ∃ n, A I n
    · have hk := Nat.find_spec h
      obtain ⟨J,hj,ha,he⟩ := hi.advance hE
        (show f (Nat.find h) ∈ N.E by rw [hf]; exact mem_range_self _) hk.1 hk.2
      exact ⟨J,hj,ha,fun _ hh ↦ ⟨_, Nat.find_min' h hh,hk.1,he⟩⟩
    exact ⟨I,hi,Advance.refl,fun n h' ↦ (h ⟨n,h'⟩).elim⟩
  obtain ⟨s,-,hs,hr⟩ := sequence_of_steps (Ready.empty hn) step
  refine ⟨s,hs,fun n ↦ (hr n).1,?_⟩
  have hmono : Monotone fun n ↦ N.closure (s n) :=
    monotone_nat_of_le_succ fun n ↦ (hr n).1.mono
  intro x hx hmiss
  rw [hf] at hx
  obtain ⟨k,rfl⟩ := hx
  have he : ∀ j ∈ Iic k, ∃ n, ∀ m ≥ n,
      f j ∈ N.closure (s (m+1)) → f j ∈ N.closure (s m) := by
    intro j _
    by_cases h : ∃ n, f j ∈ N.closure (s n)
    · obtain ⟨n,hn⟩ := h
      exact ⟨n,fun _ hm _ ↦ hmono hm hn⟩
    exact ⟨0,fun m _ hh ↦ (h ⟨m+1,hh⟩).elim⟩
  obtain ⟨n,hn'⟩ := finite_tail (finite_Iic k) he
  refine ⟨n,fun m hm hc ↦ ?_⟩
  obtain ⟨j,hj,hno,hyes⟩ := (hr m).2 k ⟨hmiss m,hc⟩
  exact hno (hn' m hm j hj hyes)

/-- Joó's one-element extension for the finitary pair. The internal
sequence only grows in N-closure. -/
lemma Nice.cover [N.Finitary] (hn : Nice M N) (hE : M.E = N.E)
    (hc : N.E.Countable) (hx : x ∈ N.E) :
    ∃ J, Ready M N J ∧ x ∈ N.closure J := by
  obtain ⟨f,hf⟩ := hc.exists_eq_range ⟨x,hx⟩
  obtain ⟨s,hs⟩ := exists_run hE hn hf
  obtain ⟨n,hn⟩ := hs.covers hE hn hx
  exact ⟨_,hs.ready n,hn⟩

lemma Ready.cover [N.Finitary] (hi : Ready M N I) (hE : M.E = N.E)
    (hc : N.E.Countable) (hx : x ∈ N.E) :
    ∃ J, Ready M N J ∧ I ⊆ J ∧ x ∈ N.closure J := by
  by_cases hxI : x ∈ I
  · exact ⟨I,hi,Subset.rfl,N.subset_closure _ hi.right.subset_ground hxI⟩
  obtain ⟨J,hj,hxj⟩ := hi.nice.cover (by simp [hE])
    (hc.mono sdiff_subset) (show x ∈ (N ／ I).E from ⟨hx,hxI⟩)
  rw [contract_closure_eq,union_comm] at hxj
  exact ⟨_,hi.union hj,subset_union_left,hxj.1⟩

lemma indep_iUnion_nat [M.Finitary] {s : ℕ → Set α} (hs : Monotone s)
    (hi : ∀ n, M.Indep (s n)) : M.Indep (⋃ n, s n) := by
  apply indep_iff_forall_finite_subset_indep.2
  intro F hf hfin
  have he : ∀ x ∈ F, ∃ n, ∀ m ≥ n, x ∈ s m := by
    intro x hx
    obtain ⟨n,hn⟩ := mem_iUnion.mp (hf hx)
    exact ⟨n,fun _ hm ↦ hs hm hn⟩
  obtain ⟨n,hn⟩ := finite_tail hfin he
  exact (hi n).subset fun x hx ↦ hn n le_rfl x hx

/-- The countable input to the first cardinal induction, including
the finite and empty cases. -/
theorem countable_matchable [M.Finitary] [N.Finitary] (hE : M.E = N.E)
    (hc : N.E.Countable) (hu : Unhindered M N) : Matchable M N := by
  obtain ⟨H,hH,hH',hn⟩ := hu.normalize hE
  have hr : Ready M N H := ⟨hH,hH',hn⟩
  rcases N.E.eq_empty_or_nonempty with he | he
  · exact matchable_of_span hH (by rw [he]; exact empty_subset _) hE
  obtain ⟨f,hf⟩ := hc.exists_eq_range he
  have step : ∀ n I, Ready M N I →
      ∃ J, Ready M N J ∧ I ⊆ J ∧ f n ∈ N.closure J :=
    fun n _ h ↦ h.cover hE hc (by rw [hf]; exact mem_range_self _)
  obtain ⟨s,-,hs,ht⟩ := sequence_of_steps hr step
  have hm : Monotone s := monotone_nat_of_le_succ fun n ↦ (ht n).1
  refine matchable_of_span (indep_iUnion_nat hm fun n ↦ (hs n).left) ?_ hE
  rw [hf]
  rintro x ⟨n,rfl⟩
  exact N.closure_subset_closure (subset_iUnion s (n+1)) (ht n).2

end NW
