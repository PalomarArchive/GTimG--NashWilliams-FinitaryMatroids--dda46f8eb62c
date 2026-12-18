module

public import NashWilliams.Rows

@[expose] public section

open Set Cardinal Matroid
namespace NW
universe u
variable {α ι : Type u} {μ : Cardinal.{u}} [LinearOrder ι] {s : Scale μ ι}
  {C : Matroid α → Matroid α → Prop} {D : Set (Pair α)} {f : Set α → Set α}
  {q : Schedule s D f} {w : ℕ → Rows ι α}

/-- Only spanning in the second matroid is needed after taking the
limit of the rounds. -/
structure LimitRows (q : Schedule s D f) (v : Rows ι α) : Prop where
  size : ∀ i, #(v.X i) ≤ s.ν i
  mono : Monotone v.X
  closed : ∀ i, Closed (q.g i) (v.X i)
  basis : ∀ i, ∀ P ∈ q.d i, CoverBasis P (v.X i) (v.B i P)
  supports : ∀ i, ∀ P ∈ q.d i, ∀ j, i ≤ j →
    P.M.E ∩ v.X i ⊆ P.M.closure (v.B j P ∩ v.X i)

def rowsUnion (w : ℕ → Rows ι α) : Rows ι α :=
  ⟨fun i ↦ ⋃ n, (w n).X i,fun i P ↦ ⋃ n, (w n).B i P⟩

lemma limit_rows (hv : ∀ n, RowValid C q (w n)) (ht : ∀ n, RowStep q (w n) (w (n+1))) :
    LimitRows q (rowsUnion w) := by
  have hm : ∀ i, Monotone (fun n ↦ (w n).X i) :=
    fun i ↦ monotone_nat_of_le_succ fun n ↦ (ht n).nested i i le_rfl
  refine ⟨fun i ↦ bound_nat (s.inf i) (fun n ↦ (hv n).size i),?_,?_,?_,?_⟩
  · intro i j hij x hx
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨n+1,(ht n).nested i j hij hn⟩
  · intro i A ha hs x hx
    obtain ⟨n,hn⟩ := finite_in_union (hm i) ha hs
    exact mem_iUnion.mpr ⟨n+1,(ht n).closed i A ha (hn.trans ((ht n).nested i i le_rfl)) hx⟩
  · intro i P hP
    exact CoverBasis.limit (fun n ↦ ((hv n).active i P hP).2)
      (monotone_nat_of_le_succ fun n ↦ (ht n).keep i P hP)
  intro i P hP j hij x hx
  obtain ⟨n,hn⟩ := mem_iUnion.mp hx.2
  have hj := (ht n).nested i j hij hn
  have hi := hm i (show n ≤ n+1+1 by omega) hn
  have he := (ht (n+1)).supports i P hP j hij ⟨⟨hx.1,hj⟩,hi⟩
  exact P.M.closure_subset_closure (inter_subset_inter
    (subset_iUnion (fun k ↦ (w k).B j P) (n+1))
    (subset_iUnion (fun k ↦ (w k).X i) (n+1+1))) he

variable [WellFoundedLT ι]

/-- Restrict to the tail starting when P becomes active. On a row in
the tail its first basis restricts to a basis on the preceding union. -/
lemma LimitRows.matches {v : Rows ι α} (h : LimitRows q v) (P : Pair α) (hP : P ∈ D) :
    P.matches (⋃ i, v.X i) := by
  obtain ⟨d,hd⟩ := q.active hP
  let A (i : Ici d) := v.X i
  have he : (⋃ i, A i) = ⋃ i, v.X i := by
    refine subset_antisymm (iUnion_subset fun i ↦ subset_iUnion v.X i)
      (iUnion_subset fun i ↦ ?_)
    let k : Ici d := ⟨max d i,le_max_left d i⟩
    exact (h.mono (le_max_right d i)).trans (subset_iUnion A k)
  rw [← he]
  apply match_layers (J := fun i : Ici d ↦ v.B i P \ prior A i)
  intro i
  have hb := h.basis i P (q.mono i.property hd)
  refine joins_of_trim hb.basis.indep (hb.basis.subset.trans inter_subset_right) hb.span
    hb.basis.indep Subset.rfl ?_
  rintro x ⟨hx,hp⟩
  obtain ⟨j,hj,hx'⟩ := prior_mem.mp hp
  have hsub : v.X j ⊆ prior A i := fun _ hy ↦ prior_mem.mpr ⟨j,hj,hy⟩
  have hs := h.supports j P (q.mono j.property hd) i (le_of_lt hj)
  exact P.M.closure_subset_closure (inter_subset_inter Subset.rfl hsub) (hs ⟨hx,hx'⟩)

lemma singular_restrictions_aux [Nonempty ι] (ih : Smaller C μ)
    (hm : ℵ₀ ≤ μ) (s : Scale μ ι) (hsize : ∀ i, #ι ≤ s.ν i) : Restrictions C μ := by
  intro D hd hc f hf
  obtain ⟨q⟩ := s.schedule hd hf
  have step : ∀ (_ : ℕ) w, RowValid C q w → ∃ v, RowValid C q v ∧ RowStep q w v :=
    fun _ _ h ↦ h.next ih hsize
  obtain ⟨w,-,hv,ht⟩ := sequence_of_steps (empty_rows q hc) step
  have h := limit_rows hv ht
  exact ⟨_,s.union_size hm h.size,q.union_closed h.mono
    (fun i A ha hs ↦ (h.closed i A ha hs).trans (subset_iUnion _ i)),h.matches⟩

lemma singular_restrictions (ih : Smaller C μ) (h : ℵ₀ < μ) (hs : μ.IsSingular) :
    Restrictions C μ := by
  obtain ⟨A,ha,s,hsize⟩ := singular_scale h hs
  let _ := ha.to_subtype
  exact singular_restrictions_aux ih h.le s hsize
end NW
