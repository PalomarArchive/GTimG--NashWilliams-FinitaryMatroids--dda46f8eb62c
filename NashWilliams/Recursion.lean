module

public import NashWilliams.ChainFilter

@[expose] public section

open Set Cardinal
namespace NW

/-- Transfinite dependent choice. Each output sees the entire initial
segment, and the conclusion retains its local specification. -/
lemma choose_chain {ι β : Type*} [LinearOrder ι] [WellFoundedLT ι] [Nonempty β]
    (P : ι → β → Prop) (R : β → β → Prop) (C : ∀ i : ι, (Iio i → β) → β → Prop)
    (step : ∀ i (g : Iio i → β), (∀ j : Iio i, P j (g j)) →
      (∀ j k, j < k → R (g j) (g k)) →
      ∃ b, P i b ∧ (∀ j, R (g j) b) ∧ C i g b) :
    ∃ s : ι → β, (∀ i, P i (s i)) ∧ (∀ i j, i < j → R (s i) (s j)) ∧
      ∀ i, C i (fun j ↦ s j) (s i) := by
  classical
  let good (i : ι) (g : Iio i → β) (b : β) := P i b ∧ (∀ j, R (g j) b) ∧ C i g b
  let F (i : ι) (g : ∀ j, j < i → β) := Classical.epsilon (good i (fun j ↦ g j j.property))
  let s := wellFounded_lt.fix (C := fun _ ↦ β) F
  have hs : ∀ i, good i (fun j ↦ s j) (s i) := by
    intro i
    induction i using (wellFounded_lt (α := ι)).induction with
    | h i ih =>
      have he : ∃ b, good i (fun j ↦ s j) b :=
        step i (fun j ↦ s j) (fun j ↦ (ih j.val j.property).1)
          (fun j k hj ↦ (ih k.val k.property).2.1 ⟨j,hj⟩)
      have heq : s i = Classical.epsilon (good i (fun j ↦ s j)) :=
        WellFounded.fix_eq wellFounded_lt F i
      rw [heq]
      exact Classical.epsilon_spec he
  exact ⟨s,fun i ↦ (hs i).1,fun i j hij ↦ (hs j).2.1 ⟨i,hij⟩,fun i ↦ (hs i).2.2⟩

universe u
variable {α β : Type u} {κ : Cardinal.{u}}

/-- Meet fewer than κ obligations by extending within a relation that
admits upper bounds on chains of length less than κ. -/
lemma meet_small [Nonempty β] (P : β → Prop) (R : β → β → Prop)
    (hrefl : ∀ b, R b b) (htrans : ∀ b c d, R b c → R c d → R b d)
    (hub : ∀ (ι : Type u) [LinearOrder ι] [Nonempty ι], #ι < κ →
      ∀ g : ι → β, (∀ i, P (g i)) → (∀ i j, i < j → R (g i) (g j)) →
        ∃ t, P t ∧ ∀ i, R (g i) t)
    {s : β} (hs : P s) (D : Set α) (hd : #D < κ) (Q : α → β → Prop)
    (hq : ∀ x b c, Q x b → R b c → Q x c)
    (step : ∀ x ∈ D, ∀ b, P b → R s b → ∃ c, P c ∧ R b c ∧ Q x c) :
    ∃ t, P t ∧ R s t ∧ ∀ x ∈ D, Q x t := by
  classical
  let _ : LinearOrder D := IsWellOrder.linearOrder WellOrderingRel
  let _ : WellFoundedLT D := WellOrderingRel.isWellOrder.wf
  have upper : ∀ (ι : Type u) [LinearOrder ι], #ι < κ →
      ∀ g : ι → β, (∀ i, P (g i) ∧ R s (g i)) → (∀ i j, i < j → R (g i) (g j)) →
        ∃ t, P t ∧ R s t ∧ ∀ i, R (g i) t := by
    intro ι _ hi g hp hr
    cases isEmpty_or_nonempty ι with
    | inl => exact ⟨s,hs,hrefl s,isEmptyElim⟩
    | inr hn =>
      let i := Classical.choice hn
      obtain ⟨t,ht,hgt⟩ := hub ι hi g (fun i ↦ (hp i).1) hr
      exact ⟨t,ht,htrans _ _ _ (hp i).2 (hgt i),hgt⟩
  obtain ⟨g,hg,hr,hq'⟩ := choose_chain (fun (_ : D) b ↦ P b ∧ R s b) R
    (fun i _ b ↦ Q i b) (by
      intro i g hp hr
      obtain ⟨t,ht,hst,hgt⟩ := upper (Iio i) ((mk_subtype_le _).trans_lt hd) g hp hr
      obtain ⟨v,hv,htv,hqv⟩ := step i i.property t ht hst
      exact ⟨v,⟨hv,htrans _ _ _ hst htv⟩,fun j ↦ htrans _ _ _ (hgt j) htv,hqv⟩)
  obtain ⟨t,ht,hst,hgt⟩ := upper D hd g hg hr
  exact ⟨t,ht,hst,fun x hx ↦ hq x _ _ (hq' ⟨x,hx⟩) (hgt ⟨x,hx⟩)⟩

end NW
