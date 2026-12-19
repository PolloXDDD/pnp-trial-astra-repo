/-
  Assembly of the projection theorem. Public operations are chosen from
  x. Private tables are computed from the private suffix, independently
  of x. Assignment indices >= m read a fixed zero.
-/
import Width
import Precompute
set_option autoImplicit false
namespace Certificate

variable {S X : Type}

/-- A raw query schedule, after classifying the individual transitions. -/
inductive Query (S X : Type) where
  | publicStep : (X → Action S) → Query S X
  | privateStep : Test S → Query S X

abbrev Schedule (S X : Type) := List (Query S X)

def specialize : Schedule S X → X → Program S Assignment
  | [], _ => []
  | .publicStep f :: p, x => .pub (f x) :: specialize p x
  | .privateStep a :: p, x =>
      .bit (fun y => a.action (y a.idx)) :: specialize p x

def tests : Schedule S X → List (Test S)
  | [] => []
  | .publicStep _ :: p => tests p
  | .privateStep a :: p => a :: tests p

theorem private_only (p : Schedule S X) (x : X) (y : Assignment) (s : S) :
    future (specialize p x) y s = future (layers (tests p)) y s := by
  induction p generalizing s with
  | nil => rfl
  | cons q p ih =>
    cases q with
    | publicStep f => exact ih _
    | privateStep a =>
      simp only [specialize, tests, layers, List.map_cons, future]
      cases h : a.action (y a.idx) with
      | move f => exact ih _
      | reset r => rfl

theorem public_mass_independent (p : Schedule S X) (x : X) (y : Assignment) :
    live (specialize p x) y = live (layers (tests p)) y := by
  induction p with
  | nil => rfl
  | cons q p ih =>
    cases q with
    | publicStep f => exact ih
    | privateStep a =>
      simp only [specialize, tests, layers, List.map_cons, live]
      cases h : a.action (y a.idx) with
      | move f => exact ih
      | reset r => rfl

variable [DecidableEq S]

def groupedRun (c m : Nat) (E : Enumeration S) (x : X) :
    Schedule S X → Vec S → Vec S
  | [], v => v
  | .publicStep f :: p, v =>
    match f x with
    | .move g => groupedRun c m E x p (cap c (route E g v))
    | .reset s => groupedRun c m E x p (cap c (groupCount E m (tests p) (some s)))
  | .privateStep a :: p, v =>
    let delta := plus (contribution E m (tests p) a false)
                      (contribution E m (tests p) a true)
    groupedRun c m E x p (cap c (plus v (cap c delta)))

theorem init_equal (m : Nat) (E : Enumeration S) (p : Schedule S X)
    (h : Permutable (tests p)) (x : X) (s : S) :
    groupCount E m (tests p) (some s) =
      forecast (assignments m) (specialize p x) (fun _ => s) := by
  rw [group_forecast _ _ _ h]
  simp only [forecast, private_only]

theorem simulator_equal (c m : Nat) (E : Enumeration S) (p : Schedule S X)
    (h : Permutable (tests p)) (x : X) (v : Vec S) :
    groupedRun c m E x p v =
      simulate c E (assignments m) (specialize p x) v := by
  induction p generalizing v with
  | nil => rfl
  | cons q p ih =>
    cases q with
    | publicStep f =>
      change Permutable (tests p) at h
      simp only [groupedRun, specialize]
      cases hf : f x with
      | move g => exact ih h _
      | reset t =>
        simp only [simulate, init_equal m E p h x]
        exact ih h _
    | privateStep a =>
      have ht : Permutable (tests p) := perm_tail a (tests p) h
      simp only [groupedRun, specialize, simulate, ih ht, group_incoming _ _ _ ht]
      simp only [incoming, private_only]

def count (c m : Nat) (E : Enumeration S) (p : Schedule S X)
    (s : S) (F : S → Bool) (x : X) : Nat :=
  let init := cap c (groupCount E m (tests p) (some s))
  min c (accept E F (groupedRun c m E x p init))

theorem count_correct (c m : Nat) (E : Enumeration S) (p : Schedule S X)
    (h : Permutable (tests p)) (s : S) (F : S → Bool) (x : X)
    (hc : Compatible (specialize p x)) :
    count c m E p s F x =
      min c (total (assignments m) (fun y =>
        if F (run (specialize p x) y s) then 1 else 0)) := by
  simp only [count]
  rw [simulator_equal c m E p h, init_equal m E p h x]
  exact projection c E (assignments m) _ hc s F

/-- The mass required by decoding the slots depends only on the query suffix. -/
theorem suffix_slots (c m : Nat) (E : Enumeration S) (hne : E.all ≠ [])
    (p : Schedule S X) (x : X) (s : Assignment → S) :
    let T := total (assignments m) (live (layers (tests p)))
    ∃ a ∈ slots c E.all.length, decode T a =
      E.all.map (cap c (forecast (assignments m) (specialize p x) s)) := by
  have h := (width_certificate c E hne (specialize p x) (assignments m) s).2
  have he : live (specialize p x) = live (layers (tests p)) := funext (public_mass_independent p x)
  rw [he] at h
  exact h

/- Width two requires no side condition on a Boolean update. -/
def classify (f : Bool → Bool) : Action Bool :=
  if f false = f true then .reset (f false) else .move f

theorem classify_eval (f : Bool → Bool) (s : Bool) :
    (classify f).eval s = f s := by
  unfold classify
  split
  · cases s <;> simp_all [Action.eval]
  · rfl

def Regular (a : Action Bool) : Prop :=
  ∀ f, a = .move f → f = id ∨ f = Bool.not

theorem classify_regular (f : Bool → Bool) : Regular (classify f) := by
  intro g hg
  unfold classify at hg
  split at hg
  · contradiction
  · have he : f = g := Action.move.inj hg
    subst g
    cases a : f false <;> cases b : f true
    · simp_all
    · exact .inl (by funext i; cases i <;> simp [a,b])
    · exact .inr (by funext i; cases i <;> simp [a,b])
    · simp_all

theorem commute_bool (f g : Bool → Bool)
    (hf : f = id ∨ f = Bool.not) (hg : g = id ∨ g = Bool.not) :
    ∀ s, g (f s) = f (g s) := by
  intro s
  rcases hf with rfl|rfl <;> rcases hg with rfl|rfl <;> rfl

theorem reg_actions (a b : Action Bool) (ha : Regular a) (hb : Regular b)
    (o : Option Bool) :
    actionOn a (actionOn b o) = actionOn b (actionOn a o) := by
  cases a with
  | reset t => cases b <;> rfl
  | move f =>
    cases b with
    | reset t => rfl
    | move g =>
      cases o with
      | none => rfl
      | some s =>
        exact congrArg some (commute_bool g f (hb g rfl) (ha f rfl) s)

inductive Binary (X : Type) where
  | pub : (X → Bool → Bool) → Binary X
  | bit : Nat → (Bool → Bool → Bool) → Binary X

def binaryProgram : List (Binary X) → Schedule Bool X
  | [] => []
  | .pub f :: p => .publicStep (fun x => classify (f x)) :: binaryProgram p
  | .bit i a :: p =>
      .privateStep ⟨i,fun b => classify (a b)⟩ :: binaryProgram p

def rawRun : List (Binary X) → X → Assignment → Bool → Bool
  | [], _, _, s => s
  | .pub f :: p, x, y, s => rawRun p x y (f x s)
  | .bit i a :: p, x, y, s => rawRun p x y (a (y i) s)

theorem raw_equal (p : List (Binary X)) (x : X) (y : Assignment) (s : Bool) :
    run (specialize (binaryProgram p) x) y s = rawRun p x y s := by
  induction p generalizing s with
  | nil => rfl
  | cons a p ih =>
    cases a <;> simp [binaryProgram, rawRun, run, specialize, classify_eval, ih]

theorem priv_regular (p : List (Binary X)) (q : Test Bool)
    (hq : q ∈ tests (binaryProgram p)) (b : Bool) : Regular (q.action b) := by
  induction p with
  | nil => simp [binaryProgram, tests] at hq
  | cons t p ih =>
    cases t with
    | pub f => exact ih hq
    | bit i a =>
      simp only [binaryProgram, tests, List.mem_cons] at hq
      rcases hq with rfl|h
      · exact classify_regular _
      · exact ih h

theorem bin_permutable (p : List (Binary X)) :
    Permutable (tests (binaryProgram p)) := by
  intro a ha b hb i j o
  exact reg_actions _ _ (priv_regular p a ha i) (priv_regular p b hb j) o

theorem priv_valid (p : List (Binary X)) (x : X) (a : Assignment → Action Bool)
    (ha : Layer.bit a ∈ specialize (binaryProgram p) x) (y : Assignment) :
    Regular (a y) := by
  induction p with
  | nil => simp [binaryProgram, specialize] at ha
  | cons t p ih =>
    cases t with
    | pub f =>
      exact ih ((List.mem_cons.mp ha).resolve_left (by simp))
    | bit i f =>
      simp only [binaryProgram, specialize, List.mem_cons, Layer.bit.injEq] at ha
      rcases ha with rfl|h
      · exact classify_regular _
      · exact ih h

theorem bin_compatible (p : List (Binary X)) (x : X) :
    Compatible (specialize (binaryProgram p) x) := by
  induction p with
  | nil => trivial
  | cons t p ih =>
    cases t with
    | bit i f => exact ih
    | pub f =>
      simp only [binaryProgram, specialize]
      cases e : classify (f x) with
      | reset t => exact ih
      | move g =>
        refine ⟨?_, ih⟩
        intro a ha y w hw
        exact commute_bool g w (classify_regular _ _ e) (priv_valid p x a ha y _ hw)

def binEnum : Enumeration Bool where
  all := [false,true]
  once := by intro s; cases s <;> rfl

theorem binary_projection (p : List (Binary X)) (x : X)
    (s : Bool) (F : Bool → Bool) (c m : Nat) :
    count c m binEnum (binaryProgram p) s F x =
    min c (total (assignments m) (fun y => if F (rawRun p x y s) then 1 else 0)) := by
  rw [count_correct c m binEnum _ (bin_permutable p) s F x (bin_compatible p x)]
  simp only [raw_equal]

#print axioms Certificate.count_correct
#print axioms Certificate.suffix_slots
#print axioms Certificate.binary_projection
end Certificate
