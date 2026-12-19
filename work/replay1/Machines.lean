/-
  Equivalence between affine decision lists with affine outputs
  and oblivious two-state machines with affine queries. The list
  of gates is stored with the last transition first.
-/
import Characterization
import Minimal
set_option autoImplicit false
namespace AffineCount

structure Gate (X : Type) where
  test : X → Bool
  update : Bool → Bool → Bool

abbrev Machine (X : Type) := List (Gate X)
variable {X Y : Type}

def run : Machine X → X → Bool
  | [], _ => false
  | h :: p, x => h.update (h.test x) (run p x)

def toggle (a : X → Bool) : Gate X := ⟨a,fun b s => s ^^ b⟩
def clear (g : X → Bool) : Gate X := ⟨g,fun b s => if b then false else s⟩

def lift (u : X → Y) (p : Machine Y) : Machine X :=
  p.map (fun h => ⟨fun x => h.test (u x), h.update⟩)

theorem lift_run (u : X → Y) (p : Machine Y) (x : X) :
    run (lift u p) x = run p (u x) := by
  induction p with
  | nil => rfl
  | cons h p ih => simpa only [lift,List.map_cons,run] using congrArg (h.update (h.test (u x))) ih

variable [Space X]
def Valid (p : Machine X) := ∀ h ∈ p, Aff h.test
def Computable2 (f : X → Bool) := ∃ p : Machine X, Valid p ∧ run p = f

theorem Valid.cons {h : Gate X} {p : Machine X} (h0 : Aff h.test) (hp : Valid p) :
    Valid (h::p) := by
  intro k hk
  rcases List.mem_cons.mp hk with (e|e)
  · rw [e]; exact h0
  · exact hp _ e

theorem valid_nil : Valid ([] : Machine X) := by intro h; simp

theorem step_flag {u f : X → Bool} (hu : Aff u) (hf : Flag f)
    (t : Bool → Bool → Bool) :
    Flag (fun x => t (u x) (f x)) := by
  let g := fun b => t b false == t b true
  let a := fun b => t b false
  have e : (fun x => t (u x) (f x)) = fun x =>
      if g (u x) then a (u x) else f x ^^ a (u x) := by
    funext x
    dsimp only [g,a]
    cases f x <;> cases t (u x) false <;> cases t (u x) true <;> rfl
  rw [e]
  have ha := (bool_aff a).pre hu
  exact .branch ((bool_aff g).pre hu) ha (hf.add ha)

theorem run_flag {p : Machine X} (hp : Valid p) : Flag (run p) := by
  induction p with
  | nil => exact .last (aConst false)
  | cons h p ih =>
    exact step_flag (hp h List.mem_cons_self) (ih (fun k hk => hp k (List.mem_cons_of_mem h hk))) h.update

/-- Telescoping compilation. Each branch uses a reset and one toggle.
    The offset parameter allows the toggles to be shared by two exits. -/
theorem compile {f : X → Bool} (hf : Flag f) (t : X → Bool) (ht : Aff t) :
    ∃ p : Machine X, Valid p ∧ ∀ x, run p x = (f x ^^ t x) := by
  induction hf generalizing t with
  | @last a ha =>
    refine ⟨[toggle (fun x => a x ^^ t x)],Valid.cons (ha.add ht) valid_nil,?_⟩
    intro x; simp [toggle,run]
  | @branch g a f hg ha _ ih =>
    obtain ⟨p,hp,he⟩ := ih a ha
    refine ⟨toggle (fun x => a x ^^ t x)::clear g::p,
        Valid.cons (ha.add ht) (Valid.cons hg hp),?_⟩
    intro x
    simp only [run,toggle,clear,he]
    cases g x <;> cases f x <;> cases a x <;> cases t x <;> rfl

theorem flag_iff_machine (f : X → Bool) : Flag f ↔ Computable2 f := by
  constructor
  · intro hf
    obtain ⟨p,hp,he⟩ := compile hf _ (aConst false)
    exact ⟨p,hp,funext (fun x => by simpa using he x)⟩
  · rintro ⟨p,hp,e⟩
    rw [← e]; exact run_flag hp

theorem machine_preservation [Nonempty X] {d : Nat} (q : Nat → Bool)
    (h : Flat (fun v => edge q (val d v))) (p : Machine (X × V d)) (hp : Valid p) :
    Computable2 (fun x => q (count d (run p) x)) :=
  (flag_iff_machine _).mp (preserves q h (run_flag hp))

theorem machine_classification (q : Nat → Bool) (d : Nat) :
    Flat (fun v => edge q (val d v)) ↔
    ∀ p : Machine (Four × V d), Valid p →
       Computable2 (fun x => q (count d (run p) x)) := by
  constructor
  · intro h; exact machine_preservation q h
  · intro h
    refine (classification q d).mpr ?_
    intro t ht
    obtain ⟨p,hp,e⟩ := (flag_iff_machine t).mp ht
    rw [← e]; exact (flag_iff_machine _).mpr (h p hp)

#print axioms AffineCount.machine_preservation
#print axioms AffineCount.machine_classification
end AffineCount
