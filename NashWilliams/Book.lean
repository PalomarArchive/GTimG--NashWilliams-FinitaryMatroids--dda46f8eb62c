module

public import NashWilliams.Overlay

@[expose] public section

open Matroid Set Cardinal
namespace NW
universe u
variable {α ι : Type u} {M N : Matroid α} {X : ι → Set α} {a : ι → Packet α}
  {G : Set ι} {κ : Cardinal.{u}} {U : Set α} {j : α}

structure Active (M N : Matroid α) (κ : Cardinal.{u}) (U X : Set α) (a : Packet α) : Prop where
  sound : Sound M N X a
  small : #a.sample < κ
  inside : a.sample ⊆ U
  closed : Closed a.rule U

structure Reserve (M N : Matroid α) (κ : Cardinal.{u}) (U : Set α)
    (X : ι → Set α) (a : ι → Packet α) (G : Set ι) : Prop where
  eq : M.E = N.E
  unc : ℵ₀ < κ
  reg : κ.IsRegular
  active : ∀ i ∈ G, Active M N κ U (X i) (a i)
  initial : G.Nonempty
  fresh : ∀ i ∈ G, ∀ e L F, (a i).offer e L F → ∀ A K : Set α, #A < κ → A ⊆ U → K ⊆ A →
    L ⊆ M.closure K → e ∉ M.closure K → ∃ b ∈ G, A ⊆ X b ∧
      ∃ v D, (a b).offer v D F ∧ v ∉ M.closure (K ∪ D)

structure Book (ι α : Type u) where
  I : Set ι
  A : Set α
  K : Set α

variable {s t v : Book ι α}

def Follows (s t : Book ι α) := s.I ⊆ t.I ∧ s.A ⊆ t.A ∧ s.K ⊆ t.K

lemma Follows.refl (s : Book ι α) : Follows s s := ⟨Subset.rfl,Subset.rfl,Subset.rfl⟩
lemma Follows.trans (h : Follows s t) (h' : Follows t v) : Follows s v :=
  ⟨h.1.trans h'.1,h.2.1.trans h'.2.1,h.2.2.trans h'.2.2⟩

structure Secure (M N : Matroid α) (κ : Cardinal.{u}) (U : Set α)
    (a : ι → Packet α) (G : Set ι) (j : α) (s : Book ι α) : Prop where
  chosen : s.I ⊆ G
  num : #s.I < κ
  size : #s.A < κ
  inside : s.A ⊆ U
  closed : ∀ i ∈ s.I, Closed (a i).rule s.A
  spare : j ∈ s.A \ s.K
  paid : s.K ⊆ s.A
  indep : (onto N (areas a s.I)).Indep (insert j s.K)
  defer : areas a s.I ∩ s.A ⊆ M.closure (s.K ∪ debts a s.I)
  armed : ∀ i ∈ s.I, (a i).B ∩ (a i).sample ⊆ M.closure s.K

lemma Reserve.start (r : Reserve M N κ U X a G) :
    ∃ j s, Secure M N κ U a G j s := by
  obtain ⟨i,hi⟩ := r.initial
  have h := r.active i hi
  have hI : #({i} : Set ι) < κ :=
    (le_aleph0_iff_set_countable.2 (countable_singleton _)).trans_lt r.unc
  obtain ⟨A,ha,hA,hu,hcl⟩ := close_many (a := a) r.unc hI h.small h.inside
    (by rintro _ rfl; exact h.sound.count) (by rintro _ rfl; exact h.closed)
  obtain ⟨j,hj,hjr,hind⟩ := h.sound.spare
  have hy : areas a {i} = (a i).R := by simp [areas]
  have hd : debts a {i} = (a i).D := by simp [debts]
  let K := (a i).B ∩ A
  have hg : K ⊆ M.E :=
    (inter_subset_left.trans (h.sound.basis.trans h.sound.ground)).trans_eq r.eq.symm
  refine ⟨j,⟨{i},A,K⟩,singleton_subset_iff.mpr hi,hI,hA,hu,hcl,⟨ha hj,fun hh ↦ hjr.2 hh.1⟩,
    inter_subset_right,?_,?_,?_⟩
  · change (onto N (areas a {i})).Indep (insert j K)
    rw [hy]
    exact hind.subset (insert_subset_insert inter_subset_left)
  · change areas a {i} ∩ A ⊆ M.closure (K ∪ debts a {i})
    rw [hy,hd]
    exact h.sound.span A (hcl i rfl)
  · rintro b hb
    obtain rfl : b = i := hb
    exact (inter_subset_inter Subset.rfl ha).trans (M.subset_closure _ hg)

lemma Secure.k_ground (h : Secure M N κ U a G j s) (r : Reserve M N κ U X a G) :
    s.K ⊆ M.E :=
  ((subset_insert _ _).trans h.indep.of_contract.subset_ground).trans_eq r.eq.symm

lemma Secure.finish (h : Secure M N κ U a G j s) (r : Reserve M N κ U X a G)
    (hd : debts a s.I ⊆ M.closure s.K) : Hindered M N := by
  have hs := fun i hi ↦ (r.active i (h.chosen hi)).sound
  have hg := areas_ground hs
  have hk := h.indep.subset_ground.trans_eq (onto_ground hg)
  obtain ⟨L,hl,hi,hspan⟩ := overlay hs h.closed
  have hind := priority_pair (sdiff_subset.trans hg) hg hi h.indep
  rw [union_eq_self_of_subset_left sdiff_subset] at hind
  have hsub : insert j (s.K ∪ L) ⊆ L ∪ (insert j s.K \ (areas a s.I \ s.A)) := by
    intro x hx
    rcases mem_insert_iff.mp hx with rfl | h'
    · exact .inr ⟨mem_insert _ _,fun h' ↦ h'.2 h.spare.1⟩
    exact h'.elim (fun hx ↦ .inr ⟨mem_insert_of_mem _ hx,fun h' ↦ h'.2 (h.paid hx)⟩) Or.inl
  refine hindered_of_span (union_subset ((subset_insert _ _).trans hk) (hl.trans sdiff_subset))
    ?_ ⟨hk (mem_insert _ _),fun h' ↦ h'.elim h.spare.2
      (fun hj ↦ (hl hj).2 h.spare.1)⟩ (hind.subset hsub)
  have hcl := M.closure_subset_closure (subset_union_left (s := s.K) (t := L))
  have hA := h.defer.trans (closure_subset_closure_of_subset_closure
    (union_subset (M.subset_closure _ (h.k_ground r)) hd))
  have he := hspan univ (M.closure (s.K ∪ L))
    (fun _ _ _ _ _ ↦ subset_univ _) (by rw [closure_closure])
    (hA.trans hcl) (hd.trans hcl) (inter_subset_left.trans
      (M.subset_closure_of_subset' subset_union_right ((hl.trans (sdiff_subset.trans hg)).trans_eq
        r.eq.symm)))
  rwa [inter_univ] at he
end NW
