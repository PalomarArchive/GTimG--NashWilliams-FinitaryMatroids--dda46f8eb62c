module

public import NashWilliams.Recruit

@[expose] public section

open Matroid Set
namespace NW
variable {α : Type*} {M N : Matroid α} {p : Tasks α} {j : α} {s : Stage α}

/-- Finite character with a moving contraction onto increasing regions.
The fixed spare need not be selected into K. -/
lemma onto_limit [N.Finitary] {ι : Type*} [Nonempty ι] {Y K : ι → Set α}
    (hY : ∀ i, Y i ⊆ N.E) (hi : ∀ i, (onto N (Y i)).Indep (K i))
    (hd : ∀ A : Set α, A.Finite → A ⊆ ⋃ i, K i → ∃ i, A ⊆ K i) :
    (onto N (⋃ i, Y i)).Indep (⋃ i, K i) := by
  have hk : ∀ i, K i ⊆ Y i := fun i ↦ (hi i).subset_ground.trans_eq (onto_ground (hY i))
  apply (onto_indep_iff (iUnion_subset hY) (iUnion_mono hk)).2
  rintro C hc ⟨x,hx,hxy⟩ hsub
  obtain ⟨i,ha⟩ := hd _ (hc.finite.inter_of_left _) hsub
  apply (onto_indep_iff (hY i) (hk i)).1 (hi i) C hc ⟨x,hx,hk i (ha ⟨hx,hxy⟩)⟩
  exact (inter_subset_inter Subset.rfl (subset_iUnion Y i)).trans ha

lemma Valid.prepare_run [M.Finitary] (h : Valid M N p j s)
    (he : N.E ⊆ M.E) (hp : Supply M N p) (hc : N.E.Countable) :
    ∃ g : ℕ → Stage α, (∀ n, Valid M N p j (g n)) ∧ (∀ n, Later (g n) (g (n+1))) ∧
      (⋃ n, (g n).Y) ⊆ M.closure (⋃ n, (g n).K) := by
  obtain ⟨f,hf⟩ := hc.exists_eq_range ⟨j,h.ground (h.within (mem_insert _ _))⟩
  have step : ∀ (n : ℕ) (t : Stage α), Valid M N p j t → ∃ u, Valid M N p j u ∧
      Later t u ∧ f '' Iic n ∩ t.Y ⊆ M.closure u.K := by
    intro n t ht
    apply Possible.finite (s := t) (((finite_Iic n).image f).inter_of_left _) _ ht (Later.refl _)
    intro x hx v hv hlv
    exact hv.cover he hp (hlv.2 hx.2)
  obtain ⟨g,-,hg,hs⟩ := sequence_of_steps h step
  have hm : Monotone fun n ↦ (g n).Y := monotone_nat_of_le_succ fun n ↦ (hs n).1.2
  refine ⟨g,hg,fun n ↦ (hs n).1,?_⟩
  intro x hx
  obtain ⟨n,hn⟩ := mem_iUnion.mp hx
  obtain ⟨k,rfl⟩ := (show x ∈ range f by rw [← hf]; exact (hg n).ground hn)
  exact M.closure_subset_closure (subset_iUnion (fun n ↦ (g n).K) (max n k + 1))
    ((hs (max n k)).2 ⟨⟨k,le_max_right n k,rfl⟩,hm (le_max_left _ _) hn⟩)

lemma Valid.assemble [M.Finitary] [N.Finitary] (h : Valid M N p j s)
    (he : N.E ⊆ M.E) (hp : Supply M N p) (hc : N.E.Countable) :
    ∃ Y K, Y ⊆ N.E ∧ K ⊆ Y ∧ j ∈ Y \ K ∧ Y ⊆ M.closure K ∧ (onto N Y).Indep (insert j K) := by
  obtain ⟨g,hg,hs,hspan⟩ := h.prepare_run he hp hc
  have hki : ∀ n, (onto N (g n).Y).Indep (insert j (g n).K) :=
    fun n ↦ (hg n).indep.subset (insert_subset_insert (hg n).sub)
  have hm : Monotone fun n ↦ insert j (g n).K :=
    monotone_nat_of_le_succ fun n ↦ insert_subset_insert (hs n).1
  have hi := onto_limit (fun n ↦ (hg n).ground) hki fun _ ↦ finite_in_union hm
  have hEq : (⋃ n, insert j (g n).K) = insert j (⋃ n, (g n).K) := by
    ext x
    simp only [mem_iUnion,mem_insert_iff,exists_or,exists_const]
  rw [hEq] at hi
  have hy := iUnion_subset fun n ↦ (hg n).ground
  have hsub := hi.subset_ground.trans_eq (onto_ground hy)
  refine ⟨_,_,hy,(subset_insert _ _).trans hsub,⟨hsub (mem_insert _ _),?_⟩,hspan,hi⟩
  intro hj
  obtain ⟨n,hn⟩ := mem_iUnion.mp hj
  exact (hg n).spare ((hg n).sub hn)

lemma supply_hindered [M.Finitary] [N.Finitary] {Z : Set α}
    (he : M.E = N.E) (hc : Z.Countable)
    (hp : Supply M (tr N Z) p) (h : Valid M (tr N Z) p j s) :
    Hindered (tr M Z) (tr N Z) := by
  have hg : (tr N Z).E ⊆ M.E := inter_subset_left.trans_eq he.symm
  obtain ⟨Y,K,hy,hk,hj,hs,hi⟩ := h.assemble hg hp (hc.mono inter_subset_right)
  apply hindered_of_span hk _ hj hi
  rw [tr_closure (hk.trans (hy.trans inter_subset_right)) (hk.trans (hy.trans hg))]
  exact subset_inter hs (hy.trans inter_subset_right)
end NW
