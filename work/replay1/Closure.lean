/-
  On the Boolean cube, closure under the ternary operation
  a+b+c is equivalent to a system of affine equations, allowing
  the empty set as the inconsistent system.
-/
import BooleanSpace
set_option autoImplicit false
namespace AffineCount

variable {d : Nat}

theorem affine_rebase (a b : V d) :
    Aff (fun z : V (d+1) => if z 0 then tri a b (rest z) else rest z) := by
  intro x y z
  funext i
  have swap : ∀ a b u v w p q r : Bool,
      (if tri u v w then tri a b (tri p q r) else tri p q r) =
      tri (if u then tri a b p else p) (if v then tri a b q else q)
          (if w then tri a b r else r) := by decide
  dsimp only
  have point : ∀ (c : Bool) (u v : V d), (if c then u else v) i = if c then u i else v i := by
    intro c u v; split <;> rfl
  simp only [tri_func,point,rest]
  exact swap _ _ _ _ _ _ _ _

theorem closed_flat (D : V d → Bool)
    (h : ∀ x y z, D x → D y → D z → D (tri x y z)) : Flat D := by
  induction d with
  | zero =>
    have e : D = fun _ => D nil := by funext z; rw [nil_unique z]
    exact e.symm ▸ Flat.one (aConst (D nil))
  | succ d ih =>
    let f (b : Bool) := fun v : V d => D (put b v)
    have hf (b : Bool) : Flat (f b) := by
      apply ih
      intro x y z hx hy hz
      have e : tri (put b x) (put b y) (put b z) = put b (tri x y z) :=
        ((aConst b).putBit aId x y z).symm
      unfold f; rw [← e]; exact h _ _ _ hx hy hz
    have rep (z : V (d+1)) : f (z 0) (rest z) = D z := by simp [f]
    by_cases h0 : ∃ a, f false a
    · by_cases h1 : ∃ b, f true b
      · obtain ⟨a,ha⟩ := h0
        obtain ⟨b,hb⟩ := h1
        have compat (v : V d) : f true v = f false (tri a b v) := by
          apply Bool.eq_iff_iff.mpr
          have move (j : Bool) (u : V d) :
              tri (put false a) (put true b) (put j u) = put (!j) (tri a b u) := by
            funext i; cases i using Fin.cases <;> simp
            cases j <;> rfl
          constructor
          · intro hv
            have := h (put false a) (put true b) (put true v) ha hb hv
            rw [move] at this; exact this
          · intro hv
            have := h (put false a) (put true b) (put false (tri a b v)) ha hb hv
            have cancel : tri a b (tri a b v) = v := by
              funext i
              exact (by decide : ∀ x y z : Bool, tri x y (tri x y z) = z) _ _ _
            rw [move,cancel] at this; exact this
        have e : D = fun z => f false (if z 0 then tri a b (rest z) else rest z) := by
          funext z; rw [← rep z]
          cases z 0
          · rfl
          · exact compat _
        rw [e]
        exact (hf false).pre (affine_rebase a b)
      · have e : D = fun z => !z 0 && f false (rest z) := by
          funext z; rw [← rep z]
          cases z 0
          · simp
          · simpa using Bool.eq_false_iff.mpr (fun hv => h1 ⟨rest z,hv⟩)
        rw [e]
        exact Flat.cut (aId.atBit 0).flip ((hf false).pre aId.tail)
    · have e : D = fun z => z 0 && f true (rest z) := by
        funext z; rw [← rep z]
        cases z 0
        · simpa using Bool.eq_false_iff.mpr (fun hv => h0 ⟨rest z,hv⟩)
        · simp
      rw [e]
      exact Flat.cut (aId.atBit 0) ((hf true).pre aId.tail)

theorem missing_point {D : V d → Bool} (hd : ¬Flat D) :
    ∃ a b c, D a ∧ D b ∧ D c ∧ D (tri a b c) = false := by
  apply Classical.byContradiction
  intro h
  apply hd
  apply closed_flat
  intro x y z hx hy hz
  cases he : D (tri x y z)
  · exact False.elim (h ⟨x,y,z,hx,hy,hz,he⟩)
  · rfl

#print axioms AffineCount.missing_point
end AffineCount
