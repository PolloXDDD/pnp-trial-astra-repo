/-
  Every Boolean function on three public bits is an affine decision
  list, so no obstruction can use fewer than four public bits.
-/
import FourBits
set_option autoImplicit false
namespace AffineCount

abbrev Three := Bool × Two

theorem bool_aff (f : Bool → Bool) : Aff f := by
  have e : f = fun b => if b then f true else f false := by
    funext b; cases b <;> rfl
  have all : ∀ a b x y z : Bool, (if tri x y z then a else b) =
      tri (if x then a else b) (if y then a else b) (if z then a else b) := by decide
  rw [e]; exact all _ _

theorem two_flag (f : Two → Bool) : Flag f := by
  have e : f = fun u => if u.1 then f (true,u.2) else f (false,u.2) := by
    funext ⟨a,b⟩; cases a <;> rfl
  rw [e]
  exact .branch aFst ((bool_aff (fun b => f (true,b))).pre aSnd)
    (.last ((bool_aff (fun b => f (false,b))).pre aSnd))

def even2 (f : Two → Bool) := f tt = tri (f ff) (f ft) (f tf)

theorem use_plane (f : Three → Bool) (b : Bool) (h : even2 (fun u => f (b,u))) :
    Flag f := by
  have e : f = fun z => if z.1 == b then f (b,z.2) else f (!b,z.2) := by
    funext ⟨a,c⟩; cases b <;> cases a <;> rfl
  rw [e]
  exact .branch ((bool_aff (fun a => a == b)).pre aFst)
      ((pair_affine (fun u => f (b,u)) h).pre aSnd)
      ((two_flag (fun u => f (!b,u))).pre aSnd)

def swap12 (z : Three) : Three := (z.2.1,z.1,z.2.2)
def diagonal (z : Three) : Three := (!(z.1 ^^ z.2.1),z.2)
theorem swap_aff : Aff swap12 :=
  (aFst.pre aSnd).pair (aFst.pair (aSnd.pre aSnd))
theorem diag_aff : Aff diagonal :=
  (aFst.add (aFst.pre aSnd)).flip.pair aSnd

theorem three_flag (f : Three → Bool) : Flag f := by
  by_cases h : even2 (fun u => f (false,u))
  · exact use_plane f false h
  by_cases j : even2 (fun u => f (swap12 (false,u)))
  · exact (use_plane (fun z => f (swap12 z)) false j).pre swap_aff
  have he : even2 (fun u => f (diagonal (false,u))) := by
    have t : ∀ a b c d e g : Bool,
        d ≠ tri a b c → g ≠ tri a b e → d = tri e g c := by decide
    exact t (f (false,ff)) (f (false,ft)) (f (false,tf))
      (f (false,tt)) (f (true,ff)) (f (true,ft)) h j
  have hh := (use_plane (fun z => f (diagonal z)) false he).pre diag_aff
  have e : (fun z => f (diagonal (diagonal z))) = f := by
    funext ⟨a,b,c⟩; cases a <;> cases b <;> rfl
  rw [e] at hh
  exact hh

#print axioms AffineCount.three_flag
end AffineCount
