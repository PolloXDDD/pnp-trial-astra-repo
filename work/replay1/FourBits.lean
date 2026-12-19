/-
  A four-bit obstruction. Twelve affine planes suffice to give a
  direct, kernel-checked certificate. We use only "decide", not native
  evaluation, to check finite identities.
-/
import BooleanSpace
set_option autoImplicit false
namespace AffineCount

abbrev Two := Bool × Bool
abbrev Four := Two × Two
def ff : Two := (false,false)
def ft : Two := (false,true)
def tf : Two := (true,false)
def tt : Two := (true,true)

def plane {X : Type} [Space X] (a b c : X) : Two → X
  | (false,false) => a
  | (false,true) => b
  | (true,false) => c
  | (true,true) => tri a b c

theorem plane_bool (a b c : Bool) : Aff (plane a b c) := by
  exact (by simp only [Prod.forall]; decide : ∀ a b c : Bool, ∀ u v w : Two,
    plane a b c (tri u v w) =
    tri (plane a b c u) (plane a b c v) (plane a b c w)) a b c

theorem plane_vec {d : Nat} (a b c : V d) : Aff (plane a b c) := by
  have point : ∀ t i, plane a b c t i = plane (a i) (b i) (c i) t := by
    rintro ⟨x,y⟩ i; cases x <;> cases y <;> rfl
  intro x y z; funext i
  simp only [tri_func,point]
  exact plane_bool _ _ _ x y z

theorem pair_affine (g : Two → Bool) (h : g tt = tri (g ff) (g ft) (g tf)) : Aff g := by
  have e : g = plane (g ff) (g ft) (g tf) := by
    funext ⟨a,b⟩; cases a <;> cases b <;> first | rfl | exact h
  rw [e]; exact plane_bool _ _ _

theorem pair_repr {g : Two → Bool} (hg : Aff g) (p : Two) :
    g p = plane (g ff) (g ft) (g tf) p := by
  rcases p with ⟨a,b⟩
  cases a <;> cases b <;> first | rfl | exact hg ff ft tf

def rep (a b c d e : Bool) (p : Four) : Bool :=
  tri (plane a b c p.1) a (plane a d e p.2)

theorem rep_four {g : Four → Bool} (hg : Aff g) :
    ∃ a b c d e, g = rep a b c d e := by
  refine ⟨g (ff,ff),g (ft,ff),g (tf,ff),g (ff,ft),g (ff,tf),?_⟩
  funext ⟨u,z⟩
  have e : tri (u,ff) (ff,ff) (ff,z) = (u,z) := by apply Prod.ext <;> simp
  have h := hg (u,ff) (ff,ff) (ff,z)
  rw [e] at h
  have h1 := pair_repr (hg.pre (aId.pair (aConst ff))) u
  have h2 := pair_repr (hg.pre ((aConst ff).pair aId)) z
  rw [h,h1,h2]
  rfl

def both (u : Two) := u.1 && u.2
def active (u : Two) := !both u
def core (w : Four) := both w.1 || both w.2

def planes : List (Four × Four × Four) :=
[
    (((false,false),(false,false)),((false,false),(false,true)),((false,false),(true,false))),
    (((false,false),(false,false)),((false,true),(false,false)),((true,false),(false,false))),
    (((false,false),(false,false)),((false,true),(false,true)),((true,false),(true,false))),
    (((false,false),(false,true)),((false,true),(true,false)),((true,false),(false,false))),
    (((false,false),(false,true)),((false,true),(true,true)),((true,false),(true,true))),
    (((false,false),(true,false)),((false,true),(false,false)),((true,false),(false,true))),
    (((false,false),(true,true)),((false,true),(true,false)),((true,false),(true,true))),
    (((false,true),(false,true)),((false,true),(true,true)),((true,true),(false,false))),
    (((false,false),(true,false)),((false,false),(true,true)),((true,true),(false,false))),
    (((false,true),(false,false)),((false,true),(true,true)),((true,false),(false,true))),
    (((false,false),(false,true)),((false,true),(false,true)),((true,false),(false,true))),
    (((true,false),(false,false)),((true,false),(false,true)),((true,false),(true,false)))]

def catches (g : Four → Bool) (p : Four × Four × Four) : Bool :=
  let (x,y,z) := p
  g x && g y && g z &&
    (core (tri x y z) != tri (core x) (core y) (core z))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem check_planes : ∀ a b c d e : Bool,
    planes.any (catches (rep a b c d e)) = (a || b || c || d || e) := by decide

theorem hit {g : Four → Bool} (hg : Aff g) (hne : ∃ x, g x) :
    ∃ x y z, g x ∧ g y ∧ g z ∧
      core (tri x y z) ≠ tri (core x) (core y) (core z) := by
  obtain ⟨a,b,c,d,e,h⟩ := rep_four hg
  have h1 : planes.any (catches g) := by
    rw [h,check_planes]
    obtain ⟨x,hx⟩ := hne
    rw [h] at hx
    exact (by simp only [Prod.forall]; decide : ∀ a b c d e : Bool, ∀ x : Four, rep a b c d e x →
      (a || b || c || d || e) = true) a b c d e x hx
  obtain ⟨⟨x,y,z⟩,_,he⟩ := List.any_eq_true.mp h1
  simp only [catches,Bool.and_eq_true,bne_iff_ne] at he
  exact ⟨x,y,z,he.1.1.1,he.1.1.2,he.1.2,he.2⟩

theorem Flag.exit {X : Type} [Space X] [Nonempty X] {f : X → Bool}
    (h : Flag f) :
    ∃ g a : X → Bool, Aff g ∧ Aff a ∧ (∃ x, g x) ∧ ∀ x, g x → f x = a x := by
  induction h with
  | @last f ha =>
    obtain ⟨x⟩ := ‹Nonempty X›
    exact ⟨_,f,aConst true,ha,⟨x,rfl⟩,by intros; rfl⟩
  | @branch g a f hg ha _ ih =>
    by_cases h : ∃ x, g x
    · exact ⟨g,a,hg,ha,h,fun x hx => if_pos hx⟩
    · have e : ∀ x, g x = false := fun x => Bool.eq_false_iff.mpr (fun he => h ⟨x,he⟩)
      simpa [e] using ih

theorem core_obstruction : ¬ Flag core := by
  intro h
  obtain ⟨g,a,hg,ha,hne,he⟩ := h.exit
  obtain ⟨x,y,z,hx,hy,hz,hbad⟩ := hit hg hne
  have ht := (Flat.one hg).closed x y z hx hy hz
  apply hbad
  rw [he x hx,he y hy,he z hz,he _ ht,ha]

#print axioms AffineCount.core_obstruction
end AffineCount
