module

public import NashWilliams.Regular
public import NashWilliams.Singular

@[expose] public section

open Cardinal
namespace NW
universe u
variable {α : Type u} {C : Matroid α → Matroid α → Prop}

/-- The simultaneous induction has no restriction on the size of the
ambient type, even in its inductive hypotheses. Both the pairs and the
closures of finite inputs are bounded by the induction parameter. -/
theorem simultaneous_restrictions (hp : Preserved C) (hl : Local C)
    (μ : Cardinal.{u}) (hm : ℵ₀ ≤ μ) : Simul C μ := by
  induction μ using (wellFounded_lt (α := Cardinal.{u})).induction with
  | h μ ih =>
    apply hp.upgrade hm
    rcases hm.eq_or_lt with rfl | h
    · exact restrictions_countable hl
    rcases isRegular_or_isSingular hm with hr | hs
    · exact regular_restrictions hp ih h hr
    exact singular_restrictions ih h hs

theorem local_to_global (hp : Preserved C) (hl : Local C) : Global C :=
  global_of_simul (simultaneous_restrictions hp hl)

end NW
