module

public import NashWilliams.Enlarge
public import NashWilliams.Recursion

@[expose] public section

open Set Matroid Cardinal
namespace NW
universe u
variable {α ι : Type u} {M N : Matroid α} {X : ι → Set α} {a : ι → Packet α}
  {G : Set ι} {κ : Cardinal.{u}} {U : Set α} {j : α} {s : Book ι α}

def collect {β : Type*} (g : β → Book ι α) : Book ι α :=
  ⟨⋃ i, (g i).I, ⋃ i, (g i).A, ⋃ i, (g i).K⟩

lemma into_collect {β : Type*} (g : β → Book ι α) (i : β) : Follows (g i) (collect g) :=
  ⟨subset_iUnion (fun i ↦ (g i).I) i,subset_iUnion (fun i ↦ (g i).A) i,
    subset_iUnion (fun i ↦ (g i).K) i⟩

lemma Secure.collect [N.Finitary] {β : Type*} [LinearOrder β] [Nonempty β]
    (r : Reserve M N κ U X a G) {g : β → Book ι α}
    (hg : ∀ i, Secure M N κ U a G j (g i))
    (hm : ∀ i k, i < k → Follows (g i) (g k))
    (hI : #(⋃ i, (g i).I) < κ) (hA : #(⋃ i, (g i).A) < κ) :
    Secure M N κ U a G j (NW.collect g) := by
  have hle : ∀ i k, i ≤ k → Follows (g i) (g k) := by
    intro i k hi
    rcases hi.eq_or_lt with rfl | hlt
    · exact Follows.refl _
    exact hm i k hlt
  have hs : (NW.collect g).I ⊆ G := iUnion_subset fun i ↦ (hg i).chosen
  have hdir : Directed (· ⊆ ·) (fun i ↦ (g i).A) :=
    fun i k ↦ ⟨max i k,(hle _ _ (le_max_left i k)).2.1,(hle _ _ (le_max_right i k)).2.1⟩
  let n := Classical.arbitrary β
  refine ⟨hs,hI,hA,iUnion_subset fun i ↦ (hg i).inside,?_,
    ⟨(into_collect g n).2.1 (hg n).spare.1,?_⟩,
    iUnion_mono (fun i ↦ (hg i).paid),?_,?_,?_⟩
  · intro b hb S hf hS
    obtain ⟨i,hi⟩ := mem_iUnion.mp hb
    obtain ⟨k,hk⟩ := finite_directed hdir hf hS
    exact ((hg (max i k)).closed b ((hle _ _ (le_max_left _ _)).1 hi) S hf
      (hk.trans (hle _ _ (le_max_right _ _)).2.1)).trans (into_collect g _).2.1
  · intro hj
    obtain ⟨i,hi⟩ := mem_iUnion.mp hj
    exact (hg i).spare.2 hi
  · have hdir' : Directed (· ⊆ ·) (fun i ↦ insert j (g i).K) :=
      fun i k ↦ ⟨max i k,insert_subset_insert (hle _ _ (le_max_left i k)).2.2,
        insert_subset_insert (hle _ _ (le_max_right i k)).2.2⟩
    have hi := onto_limit
      (fun i ↦ areas_ground (fun b hb ↦ (r.active b ((hg i).chosen hb)).sound))
      (fun i ↦ (hg i).indep) (fun _ ↦ finite_directed hdir')
    have heq : areas a (NW.collect g).I = ⋃ i, areas a (g i).I := by
      refine subset_antisymm ?_ (iUnion_subset fun i ↦ areas_mono _ (into_collect g i).1)
      intro x hx
      obtain ⟨b,hb,hx⟩ := mem_iUnion₂.mp hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hb
      exact mem_iUnion.mpr ⟨i,areas_in hi hx⟩
    rw [heq]
    apply hi.subset
    apply insert_subset (mem_iUnion.mpr ⟨n,mem_insert _ _⟩)
    exact iUnion_mono fun i ↦ subset_insert _ _
  · rintro x ⟨hx,hxA⟩
    obtain ⟨b,hb,hx⟩ := mem_iUnion₂.mp hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hb
    obtain ⟨k,hk⟩ := mem_iUnion.mp hxA
    have hc := into_collect g (max i k)
    exact M.closure_subset_closure (union_subset_union hc.2.2 (debts_mono _ hc.1))
      ((hg (max i k)).defer ⟨areas_in ((hle _ _ (le_max_left _ _)).1 hi) hx,
        (hle _ _ (le_max_right _ _)).2.1 hk⟩)
  · intro b hb
    obtain ⟨i,hi⟩ := mem_iUnion.mp hb
    exact ((hg i).armed b hi).trans (M.closure_subset_closure (into_collect g i).2.2)

lemma Secure.round [N.Finitary] (h : Secure M N κ U a G j s) (r : Reserve M N κ U X a G) :
    ∃ t, Secure M N κ U a G j t ∧ Follows s t ∧ debts a s.I ⊆ M.closure t.K := by
  have hd : #(debts a s.I) < κ := by
    apply (card_biUnion_lt_iff_forall_of_isRegular r.reg h.num).mpr
    intro i hi
    have ha := r.active i (h.chosen hi)
    exact (mk_le_mk_of_subset ha.sound.tasks).trans_lt ha.small
  let _ : Nonempty (Book ι α) := ⟨s⟩
  apply meet_small (Secure M N κ U a G j) Follows Follows.refl
    (fun _ _ _ ↦ Follows.trans) _ h (debts a s.I) hd (fun x t ↦ x ∈ M.closure t.K)
    (fun _ _ _ hx hst ↦ M.closure_subset_closure hst.2.2 hx)
    (fun x hx t ht hst ↦ ht.solve r (debts_mono a hst.1 hx))
  intro β _ _ hb g hg hm
  refine ⟨NW.collect g,Secure.collect r hg hm ?_ ?_,into_collect g⟩
  · exact (card_iUnion_lt_iff_forall_of_isRegular r.reg hb).mpr fun i ↦ (hg i).num
  exact (card_iUnion_lt_iff_forall_of_isRegular r.reg hb).mpr fun i ↦ (hg i).size

/-- Processing all old tasks at each round needs only countably many
rounds, since the regular bound is uncountable. -/
theorem Reserve.hindered [N.Finitary] (r : Reserve M N κ U X a G) : Hindered M N := by
  obtain ⟨j,s,h⟩ := r.start
  obtain ⟨g,-,hg,ht⟩ := sequence_of_steps h (fun _ _ h' ↦ h'.round r)
  have hm : ∀ n m : ℕ, n < m → Follows (g n) (g m) := by
    intro n m hnm
    induction m, hnm using Nat.le_induction with
    | base => exact (ht n).1
    | succ m _ ih => exact ih.trans (ht m).1
  have hfin := Secure.collect r hg hm
    (small_nat r.unc r.reg (fun i ↦ (hg i).num)) (small_nat r.unc r.reg (fun i ↦ (hg i).size))
  apply hfin.finish r
  intro x hx
  obtain ⟨b,hb,hx⟩ := mem_iUnion₂.mp hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hb
  exact M.closure_subset_closure (into_collect g (i+1)).2.2 ((ht i).2 (debts_in hi hx))

end NW
